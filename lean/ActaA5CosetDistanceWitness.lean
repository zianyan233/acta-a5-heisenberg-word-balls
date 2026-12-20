module

public import ActaA5SignedWordMetric
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega

/-! Acta A.5: finite residue colors, coset-distance coordinates and the
    all-pair word-ball witness. Source-only; not compiled. -/

@[expose] public section

namespace ActaA5CosetDistance
open ActaA5Coordinates ActaA5SignedWord

def ColorOK (c : Coord) : Prop :=
  (0 ≤ c.x ∧ c.x < colorMod) ∧ (0 ≤ c.y ∧ c.y < colorMod) ∧
    (0 ≤ c.m ∧ c.m < colorMod)

abbrev Color := {c : Coord // ColorOK c}

theorem color_inRange (g : Coord) : ColorOK (color g) := by
  have hh : 0 < colorMod := by norm_num [colorMod]
  exact ⟨⟨Int.emod_nonneg _ (ne_of_gt hh), Int.emod_lt_of_pos _ hh⟩,
    ⟨Int.emod_nonneg _ (ne_of_gt hh), Int.emod_lt_of_pos _ hh⟩,
    ⟨Int.emod_nonneg _ (ne_of_gt hh), Int.emod_lt_of_pos _ hh⟩⟩

def tag (g : Coord) : Color := ⟨color g, color_inRange g⟩

abbrev ColorTuple := Fin 262144 × Fin 262144 × Fin 262144

def encodeColor (c : Color) : ColorTuple :=
  (⟨c.val.x.toNat, (Int.toNat_lt c.property.1.1).mpr (by
       simpa [colorMod] using c.property.1.2)⟩,
   ⟨c.val.y.toNat, (Int.toNat_lt c.property.2.1.1).mpr (by
       simpa [colorMod] using c.property.2.1.2)⟩,
   ⟨c.val.m.toNat, (Int.toNat_lt c.property.2.2.1).mpr (by
       simpa [colorMod] using c.property.2.2.2)⟩)

def decodeColor (v : ColorTuple) : Color := by
  refine ⟨⟨v.1.val, v.2.1.val, v.2.2.val⟩, ?_⟩
  have hx : (v.1.val : ℤ) < colorMod := by
    have hh := v.1.isLt
    unfold colorMod
    exact_mod_cast hh
  have hy : (v.2.1.val : ℤ) < colorMod := by
    have hh := v.2.1.isLt
    unfold colorMod
    exact_mod_cast hh
  have hm : (v.2.2.val : ℤ) < colorMod := by
    have hh := v.2.2.isLt
    unfold colorMod
    exact_mod_cast hh
  exact ⟨⟨Int.natCast_nonneg _, hx⟩, ⟨Int.natCast_nonneg _, hy⟩,
    ⟨Int.natCast_nonneg _, hm⟩⟩

def colorEquiv : Color ≃ ColorTuple where
  toFun := encodeColor
  invFun := decodeColor
  left_inv c := by
    apply Subtype.ext
    apply Coord.ext_coords
    · exact Int.toNat_of_nonneg c.property.1.1
    · exact Int.toNat_of_nonneg c.property.2.1.1
    · exact Int.toNat_of_nonneg c.property.2.2.1
  right_inv v := by
    apply Prod.ext
    · apply Fin.ext
      exact Int.toNat_natCast v.1.val
    · apply Prod.ext
      · apply Fin.ext
        exact Int.toNat_natCast v.2.1.val
      · apply Fin.ext
        exact Int.toNat_natCast v.2.2.val

instance : Fintype Color := Fintype.ofEquiv ColorTuple colorEquiv.symm

theorem card_color : Fintype.card Color = 262144 ^ 3 := by
  rw [Fintype.card_congr colorEquiv]
  norm_num [ColorTuple, Fintype.card_prod]

theorem coset_nonempty (i : ℕ) (c : Color) : ∃ s, InCoset i c.val s :=
  coset_nonempty_of_inRange i c.val c.property.1 c.property.2.1 c.property.2.2

theorem exists_coset_length (i : ℕ) (c : Color) (g : Coord) :
    ∃ d : ℕ, ∃ s, InCoset i c.val s ∧ wordDist g s = d := by
  obtain ⟨s, hs⟩ := coset_nonempty i c
  exact ⟨wordDist g s, s, hs, rfl⟩

/-- Distance to the whole (untruncated) congruence color in the true word metric. -/
noncomputable def coordinate (i : ℕ) (c : Color) (g : Coord) : ℕ := by
  classical
  exact Nat.find (exists_coset_length i c g)

theorem coordinate_min_attained (i : ℕ) (c : Color) (g : Coord) :
    ∃ s, InCoset i c.val s ∧ wordDist g s = coordinate i c g := by
  classical
  exact Nat.find_spec (exists_coset_length i c g)

theorem coordinate_le {i : ℕ} {c : Color} {s : Coord} (g : Coord)
    (hs : InCoset i c.val s) : coordinate i c g ≤ wordDist g s := by
  classical
  exact Nat.find_min' (exists_coset_length i c g) ⟨s, hs, rfl⟩

/-- Both orders of this inequality express the 1-Lipschitz coordinate. -/
theorem coordinate_lipschitz (i : ℕ) (c : Color) (g g' : Coord) :
    coordinate i c g ≤ wordDist g g' + coordinate i c g' := by
  obtain ⟨s, hs, hmin⟩ := coordinate_min_attained i c g'
  calc
    _ ≤ wordDist g s := coordinate_le g hs
    _ ≤ wordDist g g' + wordDist g' s := wordDist_triangle g g' s
    _ = _ := by rw [hmin]

/-- A single actual color separates the ordered pair at its chosen dyadic scale. -/
theorem coordinate_scale_witness (i : ℕ) {g g' : Coord}
    (hlo : dyadic i ≤ wordDist g g') (hhi : wordDist g g' < 2 * dyadic i) :
    ∃ c : Color,
      16 * coordinate i c g ≤ dyadic i ∧
      15 * dyadic i ≤ 16 * coordinate i c g' := by
  let s := roundCenter (width i : ℤ) g
  let c := tag (roundIndex (width i : ℤ) g)
  have hs : InCoset i c.val s := round_inCoset i g
  have hsg : 16 * wordDist s g ≤ dyadic i := roundCenter_close i g
  refine ⟨c, ?_, ?_⟩
  · have hnear := coordinate_le (i := i) (c := c) g hs
    rw [wordDist_comm g s] at hnear
    omega
  · obtain ⟨p, hp, hmin⟩ := coordinate_min_attained i c g'
    by_cases he : s = p
    · subst p
      have htri := wordDist_triangle g s g'
      rw [wordDist_comm g s, wordDist_comm s g'] at htri
      omega
    · have hsep := sameCoset_wordDist_far i c.val hs hp he
      have htr₁ := wordDist_triangle s g p
      have htr₂ := wordDist_triangle g g' p
      omega

theorem coordinate_four_separates (i : ℕ) {g g' : Coord}
    (hlo : dyadic i ≤ wordDist g g') (hhi : wordDist g g' < 2 * dyadic i) :
    ∃ c : Color, 4 * coordinate i c g + wordDist g g' ≤ 4 * coordinate i c g' := by
  obtain ⟨c, hx, hy⟩ := coordinate_scale_witness i hlo hhi
  exact ⟨c, by omega⟩

theorem dyadic_succ (i : ℕ) : dyadic (i + 1) = 2 * dyadic i := by
  simp [dyadic, pow_succ, Nat.mul_comm]

theorem chooseScale {N r : ℕ} (hr : 0 < r) (hmax : r ≤ dyadic N) :
    ∃ i : Fin (N + 1), dyadic i.val ≤ r ∧ r < 2 * dyadic i.val := by
  let i := Nat.findGreatest (fun j => dyadic j ≤ r) N
  have hi : i ≤ N := Nat.findGreatest_le _
  have hlo : dyadic i ≤ r := by
    have hzero : dyadic 0 ≤ r := by
      have h1 : (1 : ℕ) ≤ r := by omega
      change (2 : ℕ) ^ 0 ≤ r
      simpa only [pow_zero] using h1
    exact Nat.findGreatest_spec (P := fun j => dyadic j ≤ r) (Nat.zero_le N) hzero
  refine ⟨⟨i, by omega⟩, hlo, ?_⟩
  change r < 2 * dyadic i
  rw [← dyadic_succ]
  by_cases he : i = N
  · rw [he, dyadic_succ]
    have hp : 0 < dyadic N := Nat.two_pow_pos _
    omega
  · apply Nat.lt_of_not_ge
    intro hh
    have hi' : i + 1 ≤ N := by omega
    have hbad : i + 1 ≤ i := Nat.le_findGreatest hi' hh
    omega

/-- The finite scales 0,…,L+1 cover every distinct ordered pair in the
    literal closed B_(2^L); colors are the fixed three residues. -/
theorem wordBall_four_separates (L : ℕ) {g g' : Coord}
    (hg : g ∈ wordBall (dyadic L)) (hg' : g' ∈ wordBall (dyadic L)) (hne : g ≠ g') :
    ∃ i : Fin (L + 2), ∃ c : Color,
      4 * coordinate i.val c g + wordDist g g' ≤ 4 * coordinate i.val c g' := by
  change wordDist one g ≤ dyadic L at hg
  change wordDist one g' ≤ dyadic L at hg'
  have hp : 0 < wordDist g g' :=
    Nat.pos_of_ne_zero (fun h => hne ((wordDist_eq_zero_iff g g').mp h))
  have hd : wordDist g g' ≤ dyadic (L + 1) := by
    have ht := wordDist_triangle g one g'
    rw [wordDist_comm g one] at ht
    rw [dyadic_succ]
    omega
  obtain ⟨i, hlo, hhi⟩ := chooseScale hp hd
  obtain ⟨c, hc⟩ := coordinate_four_separates i.val hlo hhi
  exact ⟨i, c, hc⟩

abbrev CoordIndex (L : ℕ) := Fin (L + 2) × Color

theorem card_coordIndex (L : ℕ) : Fintype.card (CoordIndex L) =
    (L + 2) * 262144 ^ 3 := by
  simp [Fintype.card_prod, card_color]

noncomputable def scalarMap (L : ℕ) (g : Coord) (j : CoordIndex L) : ℝ :=
  4 * (coordinate j.1.val j.2 g : ℝ)

theorem scalarMap_lipschitz (L : ℕ) (g g' : Coord) (j : CoordIndex L) :
    |scalarMap L g j - scalarMap L g' j| ≤ 4 * (wordDist g g' : ℝ) := by
  have h₁ := coordinate_lipschitz j.1.val j.2 g g'
  have h₂ := coordinate_lipschitz j.1.val j.2 g' g
  rw [wordDist_comm g' g] at h₂
  have h₁' : (coordinate j.1.val j.2 g : ℝ) ≤
      (wordDist g g' : ℝ) + (coordinate j.1.val j.2 g' : ℝ) := by exact_mod_cast h₁
  have h₂' : (coordinate j.1.val j.2 g' : ℝ) ≤
      (wordDist g g' : ℝ) + (coordinate j.1.val j.2 g : ℝ) := by exact_mod_cast h₂
  rw [abs_le]
  constructor <;> dsimp [scalarMap] <;> linarith only [h₁', h₂']

theorem scalarMap_wordBall_separates (L : ℕ) {g g' : Coord}
    (hg : g ∈ wordBall (dyadic L)) (hg' : g' ∈ wordBall (dyadic L)) (hne : g ≠ g') :
    ∃ j : CoordIndex L, (wordDist g g' : ℝ) ≤
      |scalarMap L g' j - scalarMap L g j| := by
  obtain ⟨i, c, hc⟩ := wordBall_four_separates L hg hg' hne
  refine ⟨(i, c), ?_⟩
  have hc' : 4 * (coordinate i.val c g : ℝ) + (wordDist g g' : ℝ) ≤
      4 * (coordinate i.val c g' : ℝ) := by exact_mod_cast hc
  have hdiff : (wordDist g g' : ℝ) ≤ scalarMap L g' (i, c) - scalarMap L g (i, c) := by
    dsimp [scalarMap]
    linarith only [hc']
  exact hdiff.trans (le_abs_self _)

end ActaA5CosetDistance
