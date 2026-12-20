# Distortion of Heisenberg word balls

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25445277.svg)](https://doi.org/10.5281/zenodo.25445277)

This note gives a negative answer to Assaf Naor and Robert Young's [Question A.5, Acta Mathematica 229 (2022), p. 195](https://intlpress.com/site/pub/files/_fulltext/journals/acta/2022/0229/0001/ACTA-2022-0229-0001-a002.pdf#page=141). The proposed universal lower bound cannot replace the factor 1/K_q outside the root in Theorem A.4 by 1/K_q inside the root. The manuscript treats real q with 2 ≤ q < ∞. The Lean proof covers the sufficient q=2 counterexample, using finite-dimensional targets and the exact four-generator word metric on dyadic balls.

**What is formalized.** The final declaration is `ActaA5LiteralInfimum.not_paperBanachInfUniversalLower`. It negates the estimate with the literal finite-factor infima, including the original midpoint roots, and arbitrary real Banach targets in the purported lower bound. For every proposed positive constant, the proof constructs a complete finite-dimensional graph target and a dyadic ball with a noncontracting map of distortion at most 6. The general-q proof, exact block K_q constants, and fixed-target results are in the manuscript and are not claimed to be formalized. This does not address the separate Schatten-class question.

**Attribution.** Logarithmic-dimensional sup-norm embeddings for doubling metrics are classical; see [Gupta, Krauthgamer and Lee, FOCS 2003, Thm. 4.2](https://doi.org/10.1109/SFCS.2003.1238226) and [Elkin and Neiman, SoCG 2018, Thm. 7 and §4.2](https://doi.org/10.4230/LIPIcs.SoCG.2018.36). The latter uses separated-class distance coordinates and cites [Neiman, Theory of Computing Systems 58 (2016)](https://doi.org/10.1007/s00224-014-9567-3). The construction here makes the Heisenberg classes explicit by integer congruences and keeps the original word metric for formal checking. It is not a new general doubling-embedding theorem and makes no priority claim for the observation about A.5.

## Reproduce the Lean verification

Use Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and a clean, cached Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474`, including that checkout's pinned dependency caches. The script checks both pins and package revisions and does not fetch or install anything. Commands below assume Bash 4.4+, Git, Python 3, and the usual Linux core utilities.

```bash
# From this package's root, set LEAN and MATHLIB to absolute paths.
# LEAN is the Lean executable; MATHLIB is the Mathlib source checkout.
sha256sum -c SHA256SUMS
repo=$(pwd -P)
stage=$(mktemp -d "${TMPDIR:-/tmp}/acta-a5.XXXXXXXX")
for module in ActaA5Coordinates ActaA5SignedWordMetric ActaA5CosetDistanceWitness \
              ActaA5Q2Target ActaA5DyadicDisproof ActaA5LiteralInfimum; do
  cp "$repo/lean/$module.lean" "$stage/"
done
timeout 180s bash "$repo/verify-lean.sh" "$stage" "$LEAN" "$MATHLIB" 90 \
  bash "$repo/lean-caps.sh"
cat "$stage/logs/result.log"
```

The stage must start with exactly the six source files. The verifier builds them in order, with one Lean thread, native memory limit 1800, and kernel checking enabled. It then checks the exact quantified endpoint and all 17 audited declarations; only `propext`, `Classical.choice`, and `Quot.sound` are allowlisted. A successful run reports seven zero exits (six modules and the probe). Keep the `module` headers; a legacy import mode loads a much larger private artifact set. V10's two linter-only letI warnings do not affect the proof or axiom report.

## Supplementary finite smoke test

```bash
python3 -I -B certificates/verify.py
```

This independent integer-only regression tests coordinate transport, rounding and separated colors, and exact small-ball pair distances. Expected totals: 162 chart products, 12,005 near-box checks, 3,780 same-color checks, and all 2,756 distinct ordered pairs in the 53-point B_3, using exact distances available in the 593-point B_6. It is a finite smoke test, not a substitute for the Lean verifier.

The manuscript source is `paper/main.tex`. The portable TeX profile uses Latin Modern (`lmodern`) with `amsmath`, `amssymb`, `amsthm`, and `hyperref`. Two runs of `pdflatex -interaction=nonstopmode -halt-on-error main.tex` from `paper/` resolve the references. A PDF should correspond exactly to the source in the manifest.
