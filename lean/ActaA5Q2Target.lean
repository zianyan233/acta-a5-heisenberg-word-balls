module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.Equiv
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Static A.5 Q2 direct norm candidate, not compiled. The ambient is the original
algebraic WithLp graph carrier, but no ambient norm is installed. The subtype
has the same graph norm directly. The scalar triangle step uses polynomial
nonnegativity and finite sums, not PiLp, ProdLp, or inner products. -/

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal NNReal

namespace ActaA5DirectNorm

/-- Optimize a binary nonnegative quadratic form without an analytic Cauchy theorem. -/
theorem quadratic_cross_upper {u v c : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hform : ∀ a b : ℝ, 0 ≤ a ^ 2 * u + 2 * a * b * c + b ^ 2 * v) :
    c ≤ Real.sqrt u * Real.sqrt v := by
  let s : ℝ := Real.sqrt u
  let t : ℝ := Real.sqrt v
  have hs : 0 < s := Real.sqrt_pos.2 hu
  have ht : 0 < t := Real.sqrt_pos.2 hv
  have hs2 : s ^ 2 = u := Real.sq_sqrt hu.le
  have ht2 : t ^ 2 = v := Real.sq_sqrt hv.le
  have h := hform t (-s)
  rw [← hs2, ← ht2] at h
  have he :
      t ^ 2 * s ^ 2 + 2 * t * (-s) * c + (-s) ^ 2 * t ^ 2 =
        (2 * s * t) * (s * t - c) := by ring
  rw [he] at h
  have hp : 0 < (2 : ℝ) * s * t := mul_pos (mul_pos (by norm_num) hs) ht
  have hdiff : 0 ≤ s * t - c := by
    by_contra hn
    exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg hp (lt_of_not_ge hn))
  exact sub_nonneg.mp hdiff

/-- Finish the nonzero-vector triangle step from the quadratic form and
the squared upper estimate for the proposed norm of the sum. -/
theorem quadratic_triangle {u v c q : ℝ} (hu : 0 < u) (hv : 0 < v) (hq : 0 ≤ q)
    (hform : ∀ a b : ℝ, 0 ≤ a ^ 2 * u + 2 * a * b * c + b ^ 2 * v)
    (hbound : q ≤ u + v + 2 * c) :
    Real.sqrt q ≤ Real.sqrt u + Real.sqrt v := by
  have hc := quadratic_cross_upper hu hv hform
  have hq' : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have huv : 0 ≤ Real.sqrt u + Real.sqrt v :=
    add_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)
  apply (sq_le_sq₀ hq' huv).1
  rw [Real.sq_sqrt hq]
  calc
    q ≤ u + v + 2 * c := hbound
    _ ≤ u + v + 2 * (Real.sqrt u * Real.sqrt v) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by norm_num))
    _ = (Real.sqrt u + Real.sqrt v) ^ 2 := by
      calc
        _ = (Real.sqrt u) ^ 2 + (Real.sqrt v) ^ 2 +
              2 * (Real.sqrt u * Real.sqrt v) := by
          rw [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
        _ = _ := by ring

end ActaA5DirectNorm

namespace ActaA5Q2Target

variable (α : Type*)

abbrev Vec := α → ℝ
abbrev L2Side := WithLp 2 (Vec α)
abbrev Ambient := WithLp 2 (Vec α × L2Side α)

def graphLin (d : ℝ) : Vec α →ₗ[ℝ] Ambient α :=
  (WithLp.linearEquiv 2 ℝ (Vec α × L2Side α)).symm.toLinearMap.comp
    ((LinearMap.id : Vec α →ₗ[ℝ] Vec α).prod
      ((Real.sqrt d)⁻¹ • (WithLp.linearEquiv 2 ℝ (Vec α)).symm.toLinearMap))

theorem graphLin_apply (d : ℝ) (x : Vec α) :
    graphLin α d x =
      WithLp.toLp 2 (x, (Real.sqrt d)⁻¹ •
        (WithLp.toLp 2 x : L2Side α)) := rfl

abbrev block (d : ℝ) : Submodule ℝ (Ambient α) := (graphLin α d).range

abbrev Target (d : ℝ) := ↥(block α d)

def pack (d : ℝ) (x : Vec α) : Target α d :=
  ⟨graphLin α d x, LinearMap.mem_range.2 ⟨x, rfl⟩⟩

theorem pack_surjective (d : ℝ) : Function.Surjective (pack α d) := by
  intro y
  obtain ⟨x, hx⟩ := LinearMap.mem_range.1 y.property
  exact ⟨x, Subtype.ext hx⟩

theorem pack_add (d : ℝ) (x y : Vec α) :
    pack α d (x + y) = pack α d x + pack α d y := by
  apply Subtype.ext
  exact (graphLin α d).map_add x y

theorem pack_sub (d : ℝ) (x y : Vec α) :
    pack α d (x - y) = pack α d x - pack α d y := by
  apply Subtype.ext
  exact (graphLin α d).map_sub x y

theorem target_finite [Fintype α] (d : ℝ) : FiniteDimensional ℝ (Target α d) := by
  change Module.Finite ℝ (LinearMap.range (graphLin α d))
  let _ : Module.Finite ℝ (Vec α) :=
    FiniteDimensional.finiteDimensional_pi ℝ
  exact Module.Finite.range (graphLin α d)

def unpack (d : ℝ) (y : Target α d) : Vec α := y.val.ofLp.1

theorem unpack_pack (d : ℝ) (x : Vec α) :
    unpack α d (pack α d x) = x := by
  change (graphLin α d x).ofLp.1 = x
  rw [graphLin_apply, WithLp.ofLp_toLp]

theorem pack_unpack (d : ℝ) (y : Target α d) :
    pack α d (unpack α d y) = y := by
  obtain ⟨x, rfl⟩ := pack_surjective α d y
  rw [unpack_pack]

theorem pack_zero (d : ℝ) : pack α d 0 = 0 := by
  apply Subtype.ext
  exact (graphLin α d).map_zero

private theorem unpack_zero (d : ℝ) : unpack α d 0 = 0 := by
  change (0 : Ambient α).ofLp.1 = 0
  rw [WithLp.ofLp_zero]
  rfl

private theorem unpack_add (d : ℝ) (x y : Target α d) :
    unpack α d (x + y) = unpack α d x + unpack α d y := by
  obtain ⟨u, rfl⟩ := pack_surjective α d x
  obtain ⟨v, rfl⟩ := pack_surjective α d y
  simp only [← pack_add, unpack_pack]

private theorem unpack_sub (d : ℝ) (x y : Target α d) :
    unpack α d (x - y) = unpack α d x - unpack α d y := by
  obtain ⟨u, rfl⟩ := pack_surjective α d x
  obtain ⟨v, rfl⟩ := pack_surjective α d y
  simp only [← pack_sub, unpack_pack]

private theorem unpack_smul (d c : ℝ) (y : Target α d) :
    unpack α d (c • y) = c • unpack α d y := by
  change (WithLp.ofLp (c • y.val)).1 = c • (WithLp.ofLp y.val).1
  rw [WithLp.ofLp_smul]
  rfl

theorem square_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 :=
  (sq_le_sq₀ ha (ha.trans h)).2 h

variable {α} [Fintype α]

def energy (x : Vec α) : ℝ := ∑ i, (x i) ^ 2

theorem energy_nonneg (x : Vec α) : 0 ≤ energy x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private theorem energy_zero : energy (0 : Vec α) = 0 := by
  simp [energy]

private theorem energy_smul (a : ℝ) (x : Vec α) :
    energy (a • x) = a ^ 2 * energy x := by
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (a * x i) ^ 2 = a ^ 2 * (x i) ^ 2
  exact mul_pow _ _ _

private def energyCross (x y : Vec α) : ℝ := ∑ i, x i * y i

private theorem energy_combo (a b : ℝ) (x y : Vec α) :
    (∑ i, (a * x i + b * y i) ^ 2) =
      a ^ 2 * energy x + (2 * a * b) * energyCross x y + b ^ 2 * energy y := by
  unfold energy energyCross
  calc
    _ = ∑ i, (a ^ 2 * (x i) ^ 2 + (2 * a * b) * (x i * y i) + b ^ 2 * (y i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

def weightedSq (w : ℝ) (x : Vec α) : ℝ := ‖x‖ ^ 2 + w * energy x

def graphWeight (d : ℝ) : ℝ := ((Real.sqrt d)⁻¹) ^ 2

private theorem graphWeight_nonneg (d : ℝ) : 0 ≤ graphWeight d :=
  sq_nonneg _

private theorem weightedSq_nonneg {w : ℝ} (hw : 0 ≤ w) (x : Vec α) :
    0 ≤ weightedSq w x :=
  add_nonneg (sq_nonneg _) (mul_nonneg hw (energy_nonneg x))

private theorem weightedSq_pos {w : ℝ} (hw : 0 ≤ w) {x : Vec α} (hx : x ≠ 0) :
    0 < weightedSq w x := by
  have h : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h2 : 0 < ‖x‖ ^ 2 := by
    rw [pow_two]
    exact mul_pos h h
  exact add_pos_of_pos_of_nonneg h2 (mul_nonneg hw (energy_nonneg x))

private theorem weightedSq_zero (w : ℝ) : weightedSq w (0 : Vec α) = 0 := by
  simp [weightedSq, energy_zero]

private theorem weightedSq_smul (w a : ℝ) (x : Vec α) :
    weightedSq w (a • x) = a ^ 2 * weightedSq w x := by
  unfold weightedSq
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, energy_smul]
  ring

private theorem weighted_triangle {w : ℝ} (hw : 0 ≤ w) (x y : Vec α) :
    Real.sqrt (weightedSq w (x + y)) ≤
      Real.sqrt (weightedSq w x) + Real.sqrt (weightedSq w y) := by
  by_cases hx : x = 0
  · subst x
    simp only [zero_add, weightedSq_zero, Real.sqrt_zero, le_refl]
  by_cases hy : y = 0
  · subst y
    simp only [add_zero, weightedSq_zero, Real.sqrt_zero, le_refl]
  let c : ℝ := ‖x‖ * ‖y‖ + w * energyCross x y
  have hform (a b : ℝ) :
      0 ≤ a ^ 2 * weightedSq w x + 2 * a * b * c + b ^ 2 * weightedSq w y := by
    have hE : 0 ≤ ∑ i, (a * x i + b * y i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    calc
      0 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 + w * ∑ i, (a * x i + b * y i) ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg hw hE)
      _ = _ := by
        rw [energy_combo]
        dsimp only [c, weightedSq]
        ring
  have hsum : energy (x + y) = energy x + 2 * energyCross x y + energy y := by
    simpa only [energy, Pi.add_apply, one_pow, one_mul, mul_one] using
      energy_combo (1 : ℝ) 1 x y
  have hbound : weightedSq w (x + y) ≤ weightedSq w x + weightedSq w y + 2 * c := by
    calc
      _ ≤ (‖x‖ + ‖y‖) ^ 2 + w * energy (x + y) :=
        add_le_add (square_mono_nonneg (norm_nonneg _) (norm_add_le x y)) le_rfl
      _ = _ := by
        rw [hsum]
        dsimp only [c, weightedSq]
        ring
  exact ActaA5DirectNorm.quadratic_triangle (weightedSq_pos hw hx) (weightedSq_pos hw hy)
    (weightedSq_nonneg hw (x + y)) hform hbound

instance instDirectNorm (d : ℝ) : Norm (Target α d) where
  norm y := Real.sqrt (weightedSq (graphWeight d) (unpack α d y))

theorem targetCore (d : ℝ) : NormedSpace.Core ℝ (Target α d) where
  norm_nonneg y := Real.sqrt_nonneg _
  norm_smul a y := by
    change Real.sqrt (weightedSq (graphWeight d) (unpack α d (a • y))) =
      ‖a‖ * Real.sqrt (weightedSq (graphWeight d) (unpack α d y))
    rw [unpack_smul, weightedSq_smul, Real.sqrt_mul (sq_nonneg a),
      Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
  norm_triangle x y := by
    change Real.sqrt (weightedSq (graphWeight d) (unpack α d (x + y))) ≤
      Real.sqrt (weightedSq (graphWeight d) (unpack α d x)) +
        Real.sqrt (weightedSq (graphWeight d) (unpack α d y))
    rw [unpack_add]
    exact weighted_triangle (graphWeight_nonneg d) _ _
  norm_eq_zero_iff y := by
    change Real.sqrt (weightedSq (graphWeight d) (unpack α d y)) = 0 ↔ y = 0
    constructor
    · intro h
      by_contra hy
      have hx : unpack α d y ≠ 0 := by
        intro hx
        apply hy
        calc
          y = pack α d (unpack α d y) := (pack_unpack α d y).symm
          _ = 0 := by rw [hx, pack_zero]
      exact (ne_of_gt (Real.sqrt_pos.2 (weightedSq_pos (graphWeight_nonneg d) hx))) h
    · rintro rfl
      rw [unpack_zero, weightedSq_zero, Real.sqrt_zero]

instance instDirectNormedAddCommGroup (d : ℝ) : NormedAddCommGroup (Target α d) :=
  NormedAddCommGroup.ofCore (targetCore d)

instance instDirectNormedSpace (d : ℝ) : NormedSpace ℝ (Target α d) :=
  NormedSpace.ofCore (targetCore d)

/-- Exact inherited graph-norm formula, with no restriction even on d. -/
theorem norm_pack_sq_all (d : ℝ) (x : Vec α) :
    ‖pack α d x‖ ^ 2 = ‖x‖ ^ 2 + graphWeight d * energy x := by
  change Real.sqrt (weightedSq (graphWeight d) (unpack α d (pack α d x))) ^ 2 = _
  rw [unpack_pack, Real.sq_sqrt (weightedSq_nonneg (graphWeight_nonneg d) x)]
  rfl

/-- Literal old declaration with d>0, now obtained from the intrinsic norm. -/
theorem norm_pack_sq {d : ℝ} (hd : 0 < d) (x : Vec α) :
    ‖pack α d x‖ ^ 2 = ‖x‖ ^ 2 + d⁻¹ * energy x := by
  have hw : graphWeight d = d⁻¹ := by
    unfold graphWeight
    rw [inv_pow, Real.sq_sqrt hd.le]
  rw [norm_pack_sq_all, hw]

private theorem vec_norm_le_pack_all (d : ℝ) (x : Vec α) :
    ‖x‖ ≤ ‖pack α d x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [norm_pack_sq_all]
  exact le_add_of_nonneg_right (mul_nonneg (graphWeight_nonneg d) (energy_nonneg x))

theorem vec_norm_le_pack {d : ℝ} (hd : 0 < d) (x : Vec α) :
    ‖x‖ ≤ ‖pack α d x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [norm_pack_sq hd]
  exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hd.le) (energy_nonneg x))

theorem sup_sq_le_energy (x : Vec α) : ‖x‖ ^ 2 ≤ energy x := by
  have hx : ‖x‖ ≤ Real.sqrt (energy x) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (f := fun j : α => (x j) ^ 2)
      (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  simpa only [Real.sq_sqrt (energy_nonneg x)] using square_mono_nonneg (norm_nonneg x) hx

theorem energy_le_of_norms {x : Vec α} {R : ℝ}
    (hx : ∀ i, ‖x i‖ ≤ R) : energy x ≤ (Fintype.card α : ℝ) * R ^ 2 := by
  calc
    energy x ≤ ∑ _i : α, R ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Real.norm_eq_abs, sq_abs] using square_mono_nonneg (norm_nonneg _) (hx i)
    _ = _ := by simp [nsmul_eq_mul]

/- Completeness uses only the complete finite sup product and two
inverse Lipschitz maps, not ambient closure or finite-dimensional completeness. -/
variable (α) in
theorem target_complete (d : ℝ) : CompleteSpace (Target α d) := by
  let C0 : ℝ := Real.sqrt (1 + graphWeight d * (Fintype.card α : ℝ))
  have hC0nn : 0 ≤ C0 := Real.sqrt_nonneg _
  let C : ℝ≥0 := ⟨C0, hC0nn⟩
  have hC0 : 0 ≤ 1 + graphWeight d * (Fintype.card α : ℝ) :=
    add_nonneg zero_le_one (mul_nonneg (graphWeight_nonneg d) (Nat.cast_nonneg _))
  have hC : C0 ^ 2 = 1 + graphWeight d * (Fintype.card α : ℝ) :=
    Real.sq_sqrt hC0
  have hUpper (x : Vec α) : ‖pack α d x‖ ≤ C0 * ‖x‖ := by
    have hE : energy x ≤ (Fintype.card α : ℝ) * ‖x‖ ^ 2 :=
      energy_le_of_norms (fun i => norm_le_pi_norm x i)
    have hR : 0 ≤ C0 * ‖x‖ := mul_nonneg hC0nn (norm_nonneg x)
    apply (sq_le_sq₀ (norm_nonneg (pack α d x)) hR).1
    rw [norm_pack_sq_all, mul_pow, hC]
    calc
      _ ≤ ‖x‖ ^ 2 + graphWeight d * ((Fintype.card α : ℝ) * ‖x‖ ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (graphWeight_nonneg d))
      _ = _ := by ring
  have hp : LipschitzWith C (pack α d) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← pack_sub]
    change ‖pack α d (x - y)‖ ≤ C0 * ‖x - y‖
    exact hUpper (x - y)
  have hu : LipschitzWith 1 (unpack α d) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← unpack_sub]
    calc
      _ ≤ ‖pack α d (unpack α d (x - y))‖ := vec_norm_le_pack_all d _
      _ = _ := by rw [pack_unpack]
  let e : Target α d ≃ᵤ Vec α :=
    { toEquiv :=
        { toFun := unpack α d
          invFun := pack α d
          left_inv := pack_unpack α d
          right_inv := unpack_pack α d }
      uniformContinuous_toFun := hu.uniformContinuous
      uniformContinuous_invFun := hp.uniformContinuous }
  exact e.completeSpace_iff.2 (inferInstance : CompleteSpace (Vec α))

/-- Admissible factors K≥1 for (A.1) at q=2, with both sides squared. -/
def GoodK2 (E : Type*) [NormedAddCommGroup E] (K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ x y : E,
    ‖x‖ ^ 2 + ‖y‖ ^ 2 / K ^ 2 ≤ (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2

private theorem sup_sq_mid (x y : Vec α) :
    ‖x‖ ^ 2 ≤ (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2 := by
  have he : (x + y) + (x - y) = (2 : ℝ) • x := by
    funext i
    change (x i + y i) + (x i - y i) = 2 * x i
    ring
  have ht := norm_add_le (x + y) (x - y)
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht
  have hs := square_mono_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg x)) ht
  nlinarith only [hs, sq_nonneg (‖x + y‖ - ‖x - y‖)]

private theorem energy_parallelogram (x y : Vec α) :
    energy (x + y) + energy (x - y) = 2 * (energy x + energy y) := by
  unfold energy
  calc
    _ = ∑ i, (((x + y) i) ^ 2 + ((x - y) i) ^ 2) := Finset.sum_add_distrib.symm
    _ = ∑ i, 2 * ((x i) ^ 2 + (y i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      change (x i + y i) ^ 2 + (x i - y i) ^ 2 = 2 * ((x i) ^ 2 + (y i) ^ 2)
      ring
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]

private theorem y_defect_le {d : ℝ} (hd : 0 < d) (y : Vec α) :
    (‖y‖ ^ 2 + d⁻¹ * energy y) / (d + 1) ≤ d⁻¹ * energy y := by
  apply (div_le_iff₀ (by linarith : 0 < d + 1)).2
  calc
    ‖y‖ ^ 2 + d⁻¹ * energy y ≤ energy y + d⁻¹ * energy y :=
      add_le_add (sup_sq_le_energy y) le_rfl
    _ = (d⁻¹ * energy y) * (d + 1) := by
      have he : d * (d⁻¹ * energy y) = energy y := by
        rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
      calc
        _ = d * (d⁻¹ * energy y) + d⁻¹ * energy y := by rw [he]
        _ = _ := by ring

theorem block_goodK2 {d : ℝ} (hd : 0 < d) :
    GoodK2 (Target α d) (Real.sqrt (d + 1)) := by
  have hd₁ : 0 < d + 1 := by linarith
  have hk : (1 : ℝ) ≤ Real.sqrt (d + 1) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hd])
  refine ⟨hk, ?_⟩
  intro X Y
  obtain ⟨x, rfl⟩ := pack_surjective α d X
  obtain ⟨y, rfl⟩ := pack_surjective α d Y
  rw [← pack_add, ← pack_sub, norm_pack_sq hd x, norm_pack_sq hd y,
    norm_pack_sq hd (x + y), norm_pack_sq hd (x - y), Real.sq_sqrt hd₁.le]
  calc
    _ ≤ (‖x‖ ^ 2 + d⁻¹ * energy x) + d⁻¹ * energy y :=
      add_le_add le_rfl (y_defect_le hd y)
    _ = ‖x‖ ^ 2 + d⁻¹ * (energy x + energy y) := by ring
    _ ≤ (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2 + d⁻¹ * (energy x + energy y) :=
      add_le_add (sup_sq_mid x y) le_rfl
    _ = (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2 +
        (d⁻¹ * (energy (x + y) + energy (x - y))) / 2 := by
      rw [energy_parallelogram]
      ring
    _ = _ := by ring

/-- Evaluate the distortion of pooling a whole finite coordinate array in one graph block. -/
theorem pack_le_six {r : ℝ} (hr : 0 ≤ r) (x : Vec α)
    (hd : 0 < (Fintype.card α : ℝ)) (hx : ∀ i, ‖x i‖ ≤ 4 * r) :
    ‖pack α (Fintype.card α : ℝ) x‖ ≤ 6 * r := by
  let d : ℝ := Fintype.card α
  change ‖pack α d x‖ ≤ 6 * r
  have h4 : 0 ≤ 4 * r := by positivity
  have h6 : 0 ≤ 6 * r := by positivity
  have hs : ‖x‖ ≤ 4 * r := (pi_norm_le_iff_of_nonneg h4).2 hx
  have he : energy x ≤ d * (4 * r) ^ 2 := energy_le_of_norms hx
  apply (sq_le_sq₀ (norm_nonneg _) h6).1
  rw [norm_pack_sq hd]
  calc
    _ ≤ (4 * r) ^ 2 + d⁻¹ * (d * (4 * r) ^ 2) :=
      add_le_add (square_mono_nonneg (norm_nonneg x) hs)
        (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hd.le))
    _ = 2 * (4 * r) ^ 2 := by
      rw [← mul_assoc d⁻¹ d, inv_mul_cancel₀ hd.ne', one_mul]
      ring
    _ ≤ (6 * r) ^ 2 := by nlinarith only [sq_nonneg r]

end ActaA5Q2Target
