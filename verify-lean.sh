#!/usr/bin/env bash
# Future authorized run only. Bash 4.4+, existing pinned caches, no installs.
set -euo pipefail
export LC_ALL=C GIT_OPTIONAL_LOCKS=0 GIT_NO_LAZY_FETCH=1 GIT_TERMINAL_PROMPT=0
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT

die() { printf 'STOP: %s\n' "$*" >&2; exit 1; }
(( $# >= 4 )) || die "usage: $0 STAGE ABS_LEAN MATHLIB SECONDS [authorized-cap-wrapper ARG ...]"
stage=$1
lean=$2
mathlib=$3
limit=$4
shift 4
runner=("$@")
[[ "$limit" =~ ^[1-9][0-9]*$ ]] || die "SECONDS must be a positive integer"
[[ "$lean" = /* && -x "$lean" ]] || die "ABS_LEAN must be an executable absolute path"
for tool in git cksum timeout python3 grep; do
  command -v "$tool" >/dev/null 2>&1 || die "missing existing tool: $tool"
done
stage=$(cd -- "$stage" && pwd -P) || die "STAGE not readable"
mathlib=$(cd -- "$mathlib" && pwd -P) || die "MATHLIB not readable"
case "$stage/" in "$mathlib/"*) die "stage must be outside the cached checkout" ;; esac
run_lean() { timeout "$limit" "${runner[@]}" "$lean" "$@"; }

lean_pin=819816b2e0a3bf405af45ae5c7af2491d8f5bee6
mathlib_pin=0df444a360eaa60ab8c11dca51a86af692955474
[[ "$(run_lean --githash)" == "$lean_pin" ]] || die "Lean commit mismatch"
[[ "$(run_lean --short-version)" == 4.33.1 ]] || die "Lean release mismatch"
[[ "$(git -C "$mathlib" rev-parse HEAD)" == "$mathlib_pin" ]] || die "Mathlib commit mismatch"
[[ "$(< "$mathlib/lean-toolchain")" == leanprover/lean4:v4.33.1 ]] ||
  die "Mathlib lean-toolchain mismatch"
git -C "$mathlib" diff --quiet --no-ext-diff HEAD -- || die "tracked Mathlib sources are dirty"
mathlib_lib="$mathlib/.lake/build/lib/lean"
[[ -d "$mathlib_lib" ]] || die "no cached Mathlib library; no verdict"
lean_lib=$(run_lean --print-libdir) || die "cannot locate Lean's standard library"
[[ -d "$lean_lib" ]] || die "no Lean standard library"

cd -- "$stage"
shopt -s dotglob nullglob
existing=(*)
(( ${#existing[@]} == 6 )) ||
  die "fresh STAGE must contain exactly six source files and nothing else"
shopt -u dotglob nullglob
modules=(
  ActaA5Coordinates
  ActaA5SignedWordMetric
  ActaA5CosetDistanceWitness
  ActaA5Q2Target
  ActaA5DyadicDisproof
  ActaA5LiteralInfimum
)
crcs=(2459815408 1659988733 2357165243 1410359603 3991474991 2876361957)
sizes=(14068 15238 9200 19249 10019 8090)
for i in "${!modules[@]}"; do
  file="${modules[$i]}.lean"
  [[ -f "$file" && ! -L "$file" ]] || die "missing real source file: $file"
  read -r crc size _ <<< "$(cksum "$file")"
  [[ "$crc" == "${crcs[$i]}" && "$size" == "${sizes[$i]}" ]] ||
    die "source byte/checksum mismatch: $file ($crc $size)"
done

mkdir logs
run_lean --version >logs/lean-version.log
printf '%s\n' "$mathlib_pin" >logs/mathlib-pin.log
for m in "${modules[@]}"; do cksum "$m.lean"; done >logs/source-cksum.log

# Reproduce the existing cached package path, verifying each included Git pin.
# Never run lake or fetch; if a skipped cache is needed, Lean will stop.
if ! python3 - "$mathlib" >logs/package-libdirs.log 2>logs/package-pin.log <<'PY'
from pathlib import Path
import json, re, subprocess, sys
root = Path(sys.argv[1])
manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
if manifest["packagesDir"] != ".lake/packages":
    raise SystemExit("unexpected packagesDir")
for entry in manifest["packages"]:
    name, rev = entry["name"], entry["rev"]
    if not re.fullmatch(r"[A-Za-z0-9_]+", name) or not re.fullmatch(r"[0-9a-f]{40}", rev):
        raise SystemExit("unexpected manifest package record")
    pkg = root / ".lake" / "packages" / name
    lib = pkg / ".lake" / "build" / "lib" / "lean"
    if not lib.is_dir():
        print(f"{name}\t{rev}\tno cached lib added", file=sys.stderr)
        continue
    actual = subprocess.check_output(
        ["git", "-C", str(pkg), "rev-parse", "HEAD"], text=True
    ).strip()
    if actual != rev:
        raise SystemExit(f"{name} pinned rev mismatch: {actual} != {rev}")
    if subprocess.run(
        ["git", "-C", str(pkg), "diff", "--quiet", "--no-ext-diff", "HEAD", "--"]
    ).returncode:
        raise SystemExit(f"{name} tracked sources dirty or unreadable")
    physical = lib.resolve()
    if ":" in str(physical) or "\n" in str(physical):
        raise SystemExit("invalid path separator in package cache path")
    print(str(physical))
    print(f"{name}\t{rev}\tcache on path", file=sys.stderr)
PY
then
  cat logs/package-pin.log >&2
  die "cached package pin preflight failed; no compiler verdict"
fi

case "$stage:$mathlib_lib" in *$'\n'*) die "newline in LEAN_PATH component" ;; esac
[[ "$stage" != *:* && "$mathlib_lib" != *:* ]] || die "colon in LEAN_PATH component"
LEAN_PATH="$stage:$mathlib_lib"
while IFS= read -r dir; do
  [[ -n "$dir" ]] || continue
  LEAN_PATH="$LEAN_PATH:$dir"
done <logs/package-libdirs.log
export LEAN_PATH
printf '%s\n' "$LEAN_PATH" >logs/lean-path.log

# Direct-import cache check; deeper missing dependencies fail at Lean.
for m in "${modules[@]}"; do

  IFS= read -r first < "$m.lean"
  [[ "$first" == module ]] || die "legacy source would load private imports: $m"
  while read -r vis verb name rest; do
    [[ "$vis" == public && "$verb" == import ]] || continue
    [[ -n "$name" && -z "$rest" ]] || die "invalid public import in $m: $name $rest"
    rel="${name//./\/}.olean"
    case "$name" in
      Mathlib.*) [[ -s "$mathlib_lib/$rel" ]] || die "missing cache $rel; no verdict" ;;
      Lean.*) [[ -s "$lean_lib/$rel" ]] || die "missing core cache $rel; no verdict" ;;
      ActaA5*) : ;;
      *) die "unexpected import in $m: $name" ;;
    esac
  done < "$m.lean"
done

: >logs/exit-status.tsv
run_step() {
  local label=$1 code
  shift
  # Standard checked declaration insertion; do not request a cold recheck of cached imports.
  if run_lean --root="$stage" -Ddebug.skipKernelTC=false "$@" >"logs/$label.log" 2>&1; then
    printf '%s\t0\n' "$label" >>logs/exit-status.tsv
  else
    code=$?
    printf '%s\t%s\n' "$label" "$code" >>logs/exit-status.tsv
    cat "logs/$label.log" >&2
    die "$label exited $code. Stop dependent steps; inspect log; do not retry or raise caps."
  fi
  if grep -Ei "uses .*sorry|sorryAx|native_decide|error:" "logs/$label.log" >/dev/null; then
    cat "logs/$label.log" >&2
    die "$label contains a forbidden diagnostic"
  fi
}
for m in "${modules[@]}"; do
  run_step "$m" -o "$m.olean" "$m.lean"
  [[ -s "$m.olean" ]] || die "$m has no fresh nonempty .olean"
done

cat >ActaA5AxiomProbe.lean <<'LEANPROBE'
module

import ActaA5LiteralInfimum

open ActaA5SignedWord ActaA5DyadicDisproof ActaA5LiteralInfimum

-- Explicit core endpoint: no finite-dimensional assumption on the target.
example : ¬ (∃ c : ℝ, 0 < c ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (n : ℕ),
      2 ≤ n → (kFactors E).Nonempty → (dFactors E n).Nonempty →
      c * Real.sqrt (Real.log (n : ℝ) / sInf (kFactors E)) ≤ sInf (dFactors E n)) :=
  not_paperBanachInfUniversalLower

#check ActaA5DyadicDisproof.paperWordDist_threshold
#check ActaA5LiteralInfimum.kFactors_mem_iff_sq
#check ActaA5LiteralInfimum.not_paperBanachInfUniversalLower

#print axioms ActaA5Coordinates.toPaper_relative
#print axioms ActaA5Coordinates.round_relative_inNearBox
#print axioms ActaA5SignedWord.paperPairWords_iff
#print axioms ActaA5SignedWord.paperClosedBall_eq_image
#print axioms ActaA5CosetDistance.card_coordIndex
#print axioms ActaA5CosetDistance.scalarMap_lipschitz
#print axioms ActaA5CosetDistance.scalarMap_wordBall_separates
#print axioms ActaA5Q2Target.norm_pack_sq
#print axioms ActaA5Q2Target.block_goodK2
#print axioms ActaA5Q2Target.pack_le_six
#print axioms ActaA5DyadicDisproof.dyadicMap_distortion
#print axioms ActaA5DyadicDisproof.choose_obstructing_scale
#print axioms ActaA5DyadicDisproof.paperWordDist_threshold
#print axioms ActaA5DyadicDisproof.not_paperUniversalLower
#print axioms ActaA5LiteralInfimum.kFactors_mem_iff_sq
#print axioms ActaA5LiteralInfimum.not_paperInfUniversalLower
#print axioms ActaA5LiteralInfimum.not_paperBanachInfUniversalLower
LEANPROBE
run_step ActaA5AxiomProbe ActaA5AxiomProbe.lean

# Parse the pinned Lean messages, permitting line-wrap inside an axiom list.
# Unknown format or names fail closed rather than counting as a pass.
python3 - <<'PY'
from pathlib import Path
import collections, re, sys
probe = Path("ActaA5AxiomProbe.lean").read_text(encoding="utf-8")
log = Path("logs/ActaA5AxiomProbe.log").read_text(encoding="utf-8")
want = re.findall(r"^#print axioms ([A-Za-z0-9_.]+)$", probe, re.M)
if not want or len(set(want)) != len(want):
    sys.exit("empty or duplicate requested checks")
allowed = {"propext", "Classical.choice", "Quot.sound"}
pattern = (
    r"'([A-Za-z0-9_.]+)' (?:depends on axioms:\s*\[([^\]]*)\]"
    r"|does not depend on any axioms)"
)
found = collections.defaultdict(list)
for name, csv in re.findall(pattern, log):
    found[name].append({x.strip() for x in csv.split(",") if x.strip()})
if set(found) != set(want):
    sys.exit(f"axiom reports mismatch: missing={sorted(set(want)-set(found))}, "
             f"extra={sorted(set(found)-set(want))}")
for name in want:
    if len(found[name]) != 1 or not found[name][0] <= allowed:
        sys.exit(f"axiom report not accepted: {name}: {found[name]!r}")
with Path("logs/axiom-allowlist.tsv").open("w", encoding="utf-8") as f:
    for name in want:
        print(name, ",".join(sorted(found[name][0])) or "(none)", sep="\t", file=f)
print(f"All {len(want)} pinned Lean axiom reports are allowlisted.")
PY
printf '%s\n' "PASS: six fresh modern modules plus literal infimum endpoint and axiom probe." \
  >logs/result.log
cat logs/result.log
