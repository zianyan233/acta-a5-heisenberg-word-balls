module

public import ActaA5CosetDistanceWitness
public import ActaA5Q2Target
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Acta A.5: finite-dimensional real q=2 obstruction, with literal signed
    word distance and exact dyadic witness quantifier. Source-only; not compiled. -/

@[expose] public section

noncomputable section

namespace ActaA5DyadicDisproof

open ActaA5Coordinates ActaA5SignedWord ActaA5CosetDistance ActaA5Q2Target

def palette : ℝ := (262144 : ℝ) ^ 3

theorem palette_pos : 0 < palette := by
  unfold palette
  positivity

def coordD (L : ℕ) : ℝ := Fintype.card (CoordIndex L)

theorem coordD_eq (L : ℕ) : coordD L = ((L : ℝ) + 2) * palette := by
  unfold coordD
  rw [card_coordIndex]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, palette]

theorem coordD_pos (L : ℕ) : 0 < coordD L := by
  rw [coordD_eq]
  exact mul_pos (by positivity) palette_pos

theorem coordD_cap {L : ℕ} (hl : 1 ≤ L) :
    coordD L + 1 ≤ (3 * palette + 1) * (L : ℝ) := by
  have hl' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hl
  rw [coordD_eq]
  calc
    _ ≤ (3 * (L : ℝ)) * palette + (L : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith) palette_pos.le) hl'
    _ = _ := by ring

/-- This uses the original signed word distance, not a gauge-equivalent distance.
    See paperPairWords_iff and paperClosedBall_eq_image in the imported metric module. -/
def WordDistortion {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) (D : ℝ) (f : (wordBall n) → E) : Prop :=
  ∀ g h : (wordBall n),
    (wordDist g.val h.val : ℝ) ≤ dist (f g) (f h) ∧
    dist (f g) (f h) ≤ D * (wordDist g.val h.val : ℝ)

abbrev DyadicTarget (L : ℕ) := Target (CoordIndex L) (coordD L)

def dyadicMap (L : ℕ) (g : wordBall (dyadic L)) : DyadicTarget L :=
  pack (CoordIndex L) (coordD L) (scalarMap L g.val)

theorem dyadicMap_distortion (L : ℕ) :
    WordDistortion (dyadic L) 6 (dyadicMap L) := by
  intro g h
  simp only [dist_eq_norm, dyadicMap, ← pack_sub]
  constructor
  · by_cases he : g.val = h.val
    · have hz : wordDist g.val h.val = 0 := (wordDist_eq_zero_iff _ _).2 he
      simpa only [hz, Nat.cast_zero] using
        norm_nonneg (pack (CoordIndex L) (coordD L)
          (scalarMap L g.val - scalarMap L h.val))
    · obtain ⟨j, hj⟩ := scalarMap_wordBall_separates L g.property h.property he
      have hc : (wordDist g.val h.val : ℝ) ≤
          ‖(scalarMap L g.val - scalarMap L h.val) j‖ := by
        change (wordDist g.val h.val : ℝ) ≤
          ‖scalarMap L g.val j - scalarMap L h.val j‖
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact hj
      exact hc.trans ((norm_le_pi_norm _ j).trans (vec_norm_le_pack (coordD_pos L) _))
  · apply pack_le_six (r := (wordDist g.val h.val : ℝ))
      (by positivity) _ (coordD_pos L)
    intro j
    change ‖scalarMap L g.val j - scalarMap L h.val j‖ ≤
      4 * (wordDist g.val h.val : ℝ)
    simpa only [Real.norm_eq_abs] using scalarMap_lipschitz L g.val h.val j

theorem log_dyadic (L : ℕ) :
    Real.log (dyadic L : ℝ) = (L : ℝ) * Real.log 2 := by
  norm_num [dyadic, Nat.cast_pow, Real.log_pow]

/-- Exact strict obstruction for every purported positive universal constant. -/
theorem choose_obstructing_scale {c : ℝ} (hc : 0 < c) :
    ∃ L : ℕ, 1 ≤ L ∧
      (6 : ℝ) < c * Real.sqrt (Real.log (dyadic L : ℝ) / Real.sqrt (coordD L + 1)) := by
  let A : ℝ := c ^ 4 * (Real.log 2) ^ 2
  let C : ℝ := (6 : ℝ) ^ 4 * (3 * palette + 1)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 < C := by
    dsimp [C]
    have hp := palette_pos
    positivity
  have hT : 0 < C / A := div_pos hC hA
  obtain ⟨L, hL⟩ := exists_nat_gt (C / A + 1)
  have hLone : (1 : ℝ) ≤ (L : ℝ) := by linarith
  have hLnat : 1 ≤ L := by exact_mod_cast hLone
  have hLpos : 0 < (L : ℝ) := by linarith
  have hLA : C < (L : ℝ) * A :=
    (div_lt_iff₀ hA).1 (by linarith only [hL])
  refine ⟨L, hLnat, ?_⟩
  apply lt_of_not_ge
  intro hu
  let K : ℝ := Real.sqrt (coordD L + 1)
  let ell : ℝ := Real.log (dyadic L : ℝ)
  have hk₀ : 0 < coordD L + 1 := by
    have hd := coordD_pos L
    linarith
  have hk : 0 < K := Real.sqrt_pos.2 hk₀
  have hKsq : K ^ 2 = coordD L + 1 := Real.sq_sqrt hk₀.le
  have heq : ell = (L : ℝ) * Real.log 2 := log_dyadic L
  have hell : 0 < ell := by rw [heq]; exact mul_pos hLpos hlog
  have hellK : 0 ≤ ell / K := (div_pos hell hk).le
  change c * Real.sqrt (ell / K) ≤ (6 : ℝ) at hu
  have hu₁ := square_mono_nonneg (mul_nonneg hc.le (Real.sqrt_nonneg _)) hu
  rw [mul_pow, Real.sq_sqrt hellK] at hu₁
  have hu₂ : c ^ 2 * ell ≤ (6 : ℝ) ^ 2 * K := by
    apply (div_le_iff₀ hk).1
    calc
      (c ^ 2 * ell) / K = c ^ 2 * (ell / K) := by ring
      _ ≤ (6 : ℝ) ^ 2 := hu₁
  have hu₃ : c ^ 4 * ell ^ 2 ≤ (6 : ℝ) ^ 4 * (coordD L + 1) := by
    calc
      _ = (c ^ 2 * ell) ^ 2 := by ring
      _ ≤ ((6 : ℝ) ^ 2 * K) ^ 2 :=
        square_mono_nonneg (mul_nonneg (sq_nonneg c) hell.le) hu₂
      _ = _ := by
        rw [mul_pow, hKsq]
        ring
  have hu₄ : (L : ℝ) * ((L : ℝ) * A) ≤ (L : ℝ) * C := by
    calc
      _ = c ^ 4 * ell ^ 2 := by rw [heq]; dsimp [A]; ring
      _ ≤ (6 : ℝ) ^ 4 * (coordD L + 1) := hu₃
      _ ≤ (6 : ℝ) ^ 4 * ((3 * palette + 1) * (L : ℝ)) :=
        mul_le_mul_of_nonneg_left (coordD_cap hLnat) (by positivity)
      _ = _ := by dsimp [C]; ring
  exact (not_lt_of_ge hu₄) (mul_lt_mul_of_pos_left hLA hLpos)

/-- A.5 at q=2 would imply this even on complete finite-dimensional real targets:
    c_E≤D, and K₂(E)≤every K witnessed by GoodK2, so replace the infima by D and K.
    No finiteness, completeness, or uniformly convex property of the ambient L2
    product is used in lieu of the actual graph target. -/
def UniversalLower : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [CompleteSpace E]
      (n : ℕ) (K D : ℝ) (f : (wordBall n) → E),
      2 ≤ n → GoodK2 E K → WordDistortion n D f →
      c * Real.sqrt (Real.log (n : ℝ) / K) ≤ D

theorem not_universalLower : ¬ UniversalLower := by
  rintro ⟨c, hc, H⟩
  obtain ⟨L, hL, hbad⟩ := choose_obstructing_scale hc
  let _ : FiniteDimensional ℝ (DyadicTarget L) :=
    target_finite (CoordIndex L) (coordD L)
  let _ : CompleteSpace (DyadicTarget L) :=
    target_complete (CoordIndex L) (coordD L)
  have hn : 2 ≤ dyadic L :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hL
  have hgood : GoodK2 (DyadicTarget L) (Real.sqrt (coordD L + 1)) :=
    block_goodK2 (coordD_pos L)
  have hlower := H (DyadicTarget L) (dyadic L) (Real.sqrt (coordD L + 1)) 6
    (dyadicMap L) hn hgood (dyadicMap_distortion L)
  exact (not_le_of_gt hbad) hlower

/-- Exact coordinate bijection on each of the closed paper word balls. -/
def paperPoint (n : ℕ) (g : wordBall n) : paperClosedBall n :=
  ⟨toPaper g.val, by
    rw [← paperClosedBall_eq_image n]
    exact ⟨g.val, g.property, rfl⟩⟩

theorem paperPoint_bijective (n : ℕ) : Function.Bijective (paperPoint n) := by
  constructor
  · intro g h he
    apply Subtype.ext
    apply toPaper_injective
    exact congrArg Subtype.val he
  · intro p
    have hp : p.val ∈ toPaper '' wordBall n :=
      Eq.mpr (congrArg (fun s : Set PaperCoord => p.val ∈ s)
        (paperClosedBall_eq_image n)) p.property
    obtain ⟨g, hg, he⟩ := hp
    exact ⟨⟨g, hg⟩, Subtype.ext he⟩

def paperBallEquiv (n : ℕ) : (wordBall n) ≃ (paperClosedBall n) :=
  Equiv.ofBijective (paperPoint n) (paperPoint_bijective n)

def paperWordDist {n : ℕ} (p q : paperClosedBall n) : ℕ :=
  wordDist ((paperBallEquiv n).symm p).val ((paperBallEquiv n).symm q).val

/-- Thus paperWordDist is exactly the minimum length of an original four-letter
    word for the relative point, for pairs anywhere in the original closed ball. -/
theorem paperWordDist_threshold {n : ℕ} (p q : paperClosedBall n) (t : ℕ) :
    paperWordDist p q ≤ t ↔ ∃ w : List Letter, w.length ≤ t ∧
      paperWord w = paperRelative p.val q.val := by
  have hp : toPaper ((paperBallEquiv n).symm p).val = p.val := by
    exact congrArg Subtype.val ((paperBallEquiv n).apply_symm_apply p)
  have hq : toPaper ((paperBallEquiv n).symm q).val = q.val := by
    exact congrArg Subtype.val ((paperBallEquiv n).apply_symm_apply q)
  simpa only [paperWordDist, hp, hq] using
    (paperPairWords_iff ((paperBallEquiv n).symm p).val
      ((paperBallEquiv n).symm q).val t).symm

def PaperWordDistortion {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) (D : ℝ) (f : (paperClosedBall n) → E) : Prop :=
  ∀ p q : paperClosedBall n,
    (paperWordDist p q : ℝ) ≤ dist (f p) (f q) ∧
    dist (f p) (f q) ≤ D * (paperWordDist p q : ℝ)

def PaperUniversalLower : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [CompleteSpace E]
      (n : ℕ) (K D : ℝ) (f : (paperClosedBall n) → E),
      2 ≤ n → GoodK2 E K → PaperWordDistortion n D f →
      c * Real.sqrt (Real.log (n : ℝ) / K) ≤ D

/-- Same negative result directly in the original symmetric real coordinates. -/
theorem not_paperUniversalLower : ¬ PaperUniversalLower := by
  rintro ⟨c, hc, H⟩
  apply not_universalLower
  refine ⟨c, hc, ?_⟩
  intro E ng ns fd cmp n K D f hn hK hf
  let f' : (paperClosedBall n) → E := fun p => f ((paperBallEquiv n).symm p)
  have hf' : PaperWordDistortion n D f' := fun p q =>
    hf ((paperBallEquiv n).symm p) ((paperBallEquiv n).symm q)
  exact H E n K D f' hn hK hf'

end ActaA5DyadicDisproof
