module

public import ActaA5DyadicDisproof
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! A.5 at q=2, literal real infima on their finite domains.
    Optional source-only overlay, not a compilation receipt. -/

@[expose] public section

noncomputable section

namespace ActaA5LiteralInfimum

open ActaA5Coordinates ActaA5SignedWord ActaA5CosetDistance
  ActaA5Q2Target ActaA5DyadicDisproof

/-- Literal finite factors in (A.1): positive K, with the roots written explicitly.
    The additional inequality 1 ≤ K is derived only for a nonzero target. -/
def kFactors (E : Type*) [NormedAddCommGroup E] : Set ℝ :=
  {K | 0 < K ∧ ∀ x y : E,
    Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2 / K ^ 2) ≤
      Real.sqrt ((‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2)}

def dFactors (E : Type*) [NormedAddCommGroup E] (n : ℕ) : Set ℝ :=
  {D | 1 ≤ D ∧ ∃ f : (paperClosedBall n) → E, PaperWordDistortion n D f}

def paperK2 (E : Type*) [NormedAddCommGroup E] : ℝ :=
  sInf (kFactors E)

def paperDistortion (E : Type*) [NormedAddCommGroup E] (n : ℕ) : ℝ :=
  sInf (dFactors E n)

theorem kFactors_mem_iff_sq (E : Type*) [NormedAddCommGroup E] (K : ℝ) :
    K ∈ kFactors E ↔ 0 < K ∧ ∀ x y : E,
      ‖x‖ ^ 2 + ‖y‖ ^ 2 / K ^ 2 ≤
        (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2 := by
  unfold kFactors
  change
    (0 < K ∧ ∀ x y : E, Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2 / K ^ 2) ≤
        Real.sqrt ((‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2)) ↔ _
  constructor
  · rintro ⟨hp, hr⟩
    refine ⟨hp, fun x y => (Real.sqrt_le_sqrt_iff ?_).1 (hr x y)⟩
    positivity
  · rintro ⟨hp, hsq⟩
    exact ⟨hp, fun x y => Real.sqrt_le_sqrt (hsq x y)⟩

private theorem one_le_kFactor_of_nonzero {E : Type*} [NormedAddCommGroup E]
    {K : ℝ} (hK : K ∈ kFactors E) {y : E} (hy : y ≠ 0) : 1 ≤ K := by
  obtain ⟨hp, hsq⟩ := (kFactors_mem_iff_sq E K).1 hK
  have hy2 : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 hy) 2
  have hh : ‖y‖ ^ 2 / K ^ 2 ≤ ‖y‖ ^ 2 / 1 := by
    simpa [add_self_div_two] using hsq (0 : E) y
  have hk2 : (1 : ℝ) ≤ K ^ 2 :=
    (div_le_div_iff_of_pos_left hy2 (pow_pos hp 2) zero_lt_one).1 hh
  simpa only [Real.sqrt_one, Real.sqrt_sq hp.le] using Real.sqrt_le_sqrt hk2

private theorem kFactors_bddBelow (E : Type*) [NormedAddCommGroup E] :
    BddBelow (kFactors E) := by
  refine ⟨0, ?_⟩
  intro K hK
  exact ((kFactors_mem_iff_sq E K).1 hK).1.le

private theorem dFactors_bddBelow (E : Type*) [NormedAddCommGroup E] (n : ℕ) :
    BddBelow (dFactors E n) := by
  refine ⟨1, ?_⟩
  intro D hD
  exact (show 1 ≤ D ∧ ∃ f : (paperClosedBall n) → E, PaperWordDistortion n D f
    from hD).1

/-- For n ≥ 1 the literal word ball contains the identity and +X. A finite
    distortion witness on it forces the target to have a nonzero vector. -/
private theorem exists_nonzero_of_dFactor {E : Type*} [NormedAddCommGroup E]
    {n : ℕ} (hn : 1 ≤ n) {D : ℝ} (hD : D ∈ dFactors E n) : ∃ y : E, y ≠ 0 := by
  change 1 ≤ D ∧ ∃ f : (paperClosedBall n) → E, PaperWordDistortion n D f at hD
  obtain ⟨_, f, hf⟩ := hD
  let x0 : wordBall n :=
    ⟨ActaA5Coordinates.one, (mem_wordBall_iff n ActaA5Coordinates.one).2
      ⟨[], Nat.zero_le n, rfl⟩⟩
  let x1 : wordBall n :=
    ⟨letterPoint Letter.xp, (mem_wordBall_iff n (letterPoint Letter.xp)).2
      ⟨[Letter.xp], hn, wordPoint_single Letter.xp⟩⟩
  let p0 := paperBallEquiv n x0
  let p1 := paperBallEquiv n x1
  have hne : ActaA5Coordinates.one ≠ letterPoint Letter.xp := by
    intro he
    have hh : (0 : ℤ) = 1 := congrArg Coord.x he
    exact zero_ne_one hh
  have hpq : 0 < paperWordDist p0 p1 := by
    dsimp only [p0, p1, paperWordDist]
    simp only [Equiv.symm_apply_apply]
    change 0 < wordDist ActaA5Coordinates.one (letterPoint Letter.xp)
    exact Nat.pos_of_ne_zero (fun h => hne ((wordDist_eq_zero_iff _ _).1 h))
  have hpq' : (0 : ℝ) < (paperWordDist p0 p1 : ℝ) := by
    exact_mod_cast hpq
  have hdist : 0 < dist (f p0) (f p1) := hpq'.trans_le (hf p0 p1).1
  refine ⟨f p0 - f p1, ?_⟩
  intro hzero
  rw [dist_eq_norm, hzero, norm_zero] at hdist
  exact (lt_irrefl (0 : ℝ)) hdist

private theorem compare_of_witnesses {E : Type*} [NormedAddCommGroup E]
    {n : ℕ} {c K D : ℝ} (hc : 0 ≤ c) (hn : 1 ≤ n)
    (hK : K ∈ kFactors E) (hD : D ∈ dFactors E n)
    (h : c * Real.sqrt (Real.log (n : ℝ) / paperK2 E) ≤ paperDistortion E n) :
    c * Real.sqrt (Real.log (n : ℝ) / K) ≤ D := by
  obtain ⟨y, hy⟩ := exists_nonzero_of_dFactor hn hD
  have hk0 : 1 ≤ paperK2 E := by
    unfold paperK2
    exact le_csInf (s := kFactors E) ⟨K, hK⟩
      (fun _ hk => one_le_kFactor_of_nonzero hk hy)
  have hk1 : paperK2 E ≤ K := by
    unfold paperK2
    exact csInf_le (kFactors_bddBelow E) hK
  have hd : paperDistortion E n ≤ D := by
    unfold paperDistortion
    exact csInf_le (dFactors_bddBelow E n) hD
  have hr : Real.log (n : ℝ) / K ≤ Real.log (n : ℝ) / paperK2 E :=
    div_le_div_of_nonneg_left (Real.log_natCast_nonneg n)
      (zero_lt_one.trans_le hk0) hk1
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) hc).trans (h.trans hd)

/-- This uses the actual infima, not the existence of attained minimizing factors.
    Nonempty guards select the finite-valued branch of the paper's definitions;
    a universal lower bound would hold in particular on this branch. -/
def PaperInfUniversalLower : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [CompleteSpace E] (n : ℕ),
      2 ≤ n → (kFactors E).Nonempty → (dFactors E n).Nonempty →
      c * Real.sqrt (Real.log (n : ℝ) / paperK2 E) ≤ paperDistortion E n

theorem not_paperInfUniversalLower : ¬ PaperInfUniversalLower := by
  rintro ⟨c, hc, H⟩
  obtain ⟨L, hL, hbad⟩ := choose_obstructing_scale hc
  letI : FiniteDimensional ℝ (DyadicTarget L) :=
    target_finite (CoordIndex L) (coordD L)
  letI : CompleteSpace (DyadicTarget L) :=
    target_complete (CoordIndex L) (coordD L)
  have hn : 2 ≤ dyadic L := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hL
  have hg : GoodK2 (DyadicTarget L) (Real.sqrt (coordD L + 1)) :=
    block_goodK2 (coordD_pos L)
  have hK : Real.sqrt (coordD L + 1) ∈ kFactors (DyadicTarget L) :=
    (kFactors_mem_iff_sq (DyadicTarget L) _).2 ⟨zero_lt_one.trans_le hg.1, hg.2⟩
  let f : (paperClosedBall (dyadic L)) → DyadicTarget L := fun p =>
    dyadicMap L ((paperBallEquiv (dyadic L)).symm p)
  have hf : PaperWordDistortion (dyadic L) 6 f := fun p q =>
    dyadicMap_distortion L
      ((paperBallEquiv (dyadic L)).symm p) ((paperBallEquiv (dyadic L)).symm q)
  have hD : (6 : ℝ) ∈ dFactors (DyadicTarget L) (dyadic L) := by
    change (1 : ℝ) ≤ 6 ∧
      ∃ g : (paperClosedBall (dyadic L)) → DyadicTarget L,
        PaperWordDistortion (dyadic L) 6 g
    exact ⟨by norm_num, f, hf⟩
  have hi := H (DyadicTarget L) (dyadic L) hn ⟨_, hK⟩ ⟨_, hD⟩
  have hn1 : 1 ≤ dyadic L := (by decide : (1 : ℕ) ≤ 2).trans hn
  exact (not_le_of_gt hbad) (compare_of_witnesses hc.le hn1 hK hD hi)

/-- Arbitrary Banach targets, on the finite-valued branch. Failure on the
    finite-dimensional subfamily implies failure of this original quantifier. -/
def PaperBanachInfUniversalLower : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] (n : ℕ),
      2 ≤ n → (kFactors E).Nonempty → (dFactors E n).Nonempty →
      c * Real.sqrt (Real.log (n : ℝ) / paperK2 E) ≤ paperDistortion E n

theorem not_paperBanachInfUniversalLower : ¬ PaperBanachInfUniversalLower := by
  rintro ⟨c, hc, H⟩
  apply not_paperInfUniversalLower
  refine ⟨c, hc, ?_⟩
  intro E ng ns fd cp n hn hk hd
  exact H E n hn hk hd

end ActaA5LiteralInfimum
