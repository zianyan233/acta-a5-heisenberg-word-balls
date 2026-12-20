module

public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

/-! Acta A.5: signed integer coordinates and explicit dilation cosets.
    Source-only tranche; no compiler verdict is claimed. -/

@[expose] public section

namespace ActaA5Coordinates

structure Coord where
  x : ℤ
  y : ℤ
  m : ℤ
  deriving DecidableEq

theorem Coord.ext_coords {g h : Coord} (hx : g.x = h.x)
    (hy : g.y = h.y) (hm : g.m = h.m) : g = h := by
  cases g
  cases h
  cases hx
  cases hy
  cases hm
  rfl

def one : Coord := ⟨0, 0, 0⟩

def mul (g h : Coord) : Coord :=
  ⟨g.x + h.x, g.y + h.y, g.m + h.m - g.y * h.x⟩

def inv (g : Coord) : Coord := ⟨-g.x, -g.y, -g.m - g.y * g.x⟩

def relative (g h : Coord) : Coord := mul (inv g) h

theorem mul_assoc (f g h : Coord) : mul (mul f g) h = mul f (mul g h) := by
  apply Coord.ext_coords <;> simp [mul] <;> ring

@[simp] theorem one_mul (g : Coord) : mul one g = g := by
  apply Coord.ext_coords <;> simp [mul, one]

@[simp] theorem mul_one (g : Coord) : mul g one = g := by
  apply Coord.ext_coords <;> simp [mul, one]

@[simp] theorem inv_mul_self (g : Coord) : mul (inv g) g = one := by
  apply Coord.ext_coords <;> simp [mul, inv, one]; ring

@[simp] theorem mul_inv_self (g : Coord) : mul g (inv g) = one := by
  apply Coord.ext_coords <;> simp [mul, inv, one]; ring

@[simp] theorem inv_one : inv one = one := by rfl

@[simp] theorem inv_inv (g : Coord) : inv (inv g) = g := by
  apply Coord.ext_coords <;> simp [inv]

theorem inv_mul_rev (g h : Coord) : inv (mul g h) = mul (inv h) (inv g) := by
  apply Coord.ext_coords <;> simp [mul, inv]; ring

theorem mul_left_cancel {f g h : Coord} (e : mul f g = mul f h) : g = h := by
  have he := congrArg (mul (inv f)) e
  simpa only [← mul_assoc, inv_mul_self, one_mul] using he

theorem relative_coords (g h : Coord) :
    relative g h = ⟨h.x - g.x, h.y - g.y, h.m - g.m + g.y * (h.x - g.x)⟩ := by
  apply Coord.ext_coords <;> simp [relative, mul, inv] <;> ring

@[simp] theorem relative_x (g h : Coord) : (relative g h).x = h.x - g.x := by
  rw [relative_coords]

@[simp] theorem relative_y (g h : Coord) : (relative g h).y = h.y - g.y := by
  rw [relative_coords]

@[simp] theorem relative_m (g h : Coord) :
    (relative g h).m = h.m - g.m + g.y * (h.x - g.x) := by
  rw [relative_coords]

@[simp] theorem mul_relative (g h : Coord) : mul g (relative g h) = h := by
  rw [relative, ← mul_assoc, mul_inv_self, one_mul]

@[simp] theorem relative_self (g : Coord) : relative g g = one := inv_mul_self g

theorem relative_eq_one_iff (g h : Coord) : relative g h = one ↔ g = h := by
  constructor
  · intro he
    have hh := mul_relative g h
    rw [he, mul_one] at hh
    exact hh
  · rintro rfl
    exact relative_self g

theorem relative_reverse (g h : Coord) : relative h g = inv (relative g h) := by
  simp only [relative, inv_mul_rev, inv_inv]

theorem relative_trans (f g h : Coord) :
    mul (relative f g) (relative g h) = relative f h := by
  change mul (mul (inv f) g) (mul (inv g) h) = mul (inv f) h
  rw [mul_assoc (inv f) g (mul (inv g) h), ← mul_assoc g (inv g) h,
    mul_inv_self, one_mul]

theorem relative_left (a g h : Coord) :
    relative (mul a g) (mul a h) = relative g h := by
  unfold relative
  rw [inv_mul_rev, mul_assoc, ← mul_assoc (inv a) a h, inv_mul_self, one_mul]

def X (r : ℤ) : Coord := ⟨r, 0, 0⟩
def Y (r : ℤ) : Coord := ⟨0, r, 0⟩
def Z (r : ℤ) : Coord := ⟨0, 0, r⟩

@[simp] theorem X_zero : X 0 = one := rfl
@[simp] theorem Y_zero : Y 0 = one := rfl
@[simp] theorem Z_zero : Z 0 = one := rfl

@[simp] theorem mul_X (r s : ℤ) : mul (X r) (X s) = X (r + s) := by
  apply Coord.ext_coords <;> simp [X, mul]

@[simp] theorem mul_Y (r s : ℤ) : mul (Y r) (Y s) = Y (r + s) := by
  apply Coord.ext_coords <;> simp [Y, mul]

@[simp] theorem mul_Z (r s : ℤ) : mul (Z r) (Z s) = Z (r + s) := by
  apply Coord.ext_coords <;> simp [Z, mul]

theorem XYZ (a b m : ℤ) : mul (mul (X a) (Y b)) (Z m) = ⟨a, b, m⟩ := by
  apply Coord.ext_coords <;> simp [mul, X, Y, Z]

def comm (g h : Coord) : Coord := mul (mul (mul g h) (inv g)) (inv h)

theorem comm_X_Y (a b : ℤ) : comm (X a) (Y b) = Z (a * b) := by
  apply Coord.ext_coords <;> simp [comm, mul, inv, X, Y, Z]; ring

/-- Paper symmetric chart (x,y,m+xy/2), with integer domain. -/
abbrev PaperCoord := ℝ × ℝ × ℝ

noncomputable def toPaper (g : Coord) : PaperCoord :=
  ((g.x : ℝ), (g.y : ℝ), (g.m : ℝ) + (g.x : ℝ) * (g.y : ℝ) / 2)

noncomputable def paperMul (g h : PaperCoord) : PaperCoord :=
  (g.1 + h.1, g.2.1 + h.2.1,
    g.2.2 + h.2.2 + (g.1 * h.2.1 - g.2.1 * h.1) / 2)

theorem toPaper_mul (g h : Coord) :
    toPaper (mul g h) = paperMul (toPaper g) (toPaper h) := by
  apply Prod.ext
  · simp [toPaper, mul, paperMul]
  · apply Prod.ext
    · simp [toPaper, mul, paperMul]
    · simp [toPaper, mul, paperMul, Int.cast_add, Int.cast_sub, Int.cast_mul]; ring

theorem toPaper_injective : Function.Injective toPaper := by
  intro g h e
  have hx : ((g.x : ℤ) : ℝ) = (h.x : ℝ) :=
    congrArg (fun t : PaperCoord => t.1) e
  have hy : ((g.y : ℤ) : ℝ) = (h.y : ℝ) :=
    congrArg (fun t : PaperCoord => t.2.1) e
  have hz := congrArg (fun t : PaperCoord => t.2.2) e
  change (g.m : ℝ) + (g.x : ℝ) * (g.y : ℝ) / 2 =
    (h.m : ℝ) + (h.x : ℝ) * (h.y : ℝ) / 2 at hz
  rw [hx, hy] at hz
  have hz' : (g.m : ℝ) = (h.m : ℝ) := by linarith only [hz]
  apply Coord.ext_coords
  · exact_mod_cast hx
  · exact_mod_cast hy
  · exact_mod_cast hz'

noncomputable def paperInv (p : PaperCoord) : PaperCoord := (-p.1, -p.2.1, -p.2.2)

noncomputable def paperRelative (g h : PaperCoord) : PaperCoord := paperMul (paperInv g) h

theorem toPaper_inv (g : Coord) : toPaper (inv g) = paperInv (toPaper g) := by
  apply Prod.ext
  · simp [toPaper, inv, paperInv]
  · apply Prod.ext
    · simp [toPaper, inv, paperInv]
    · simp [toPaper, inv, paperInv, Int.cast_sub, Int.cast_neg, Int.cast_mul]; ring

theorem toPaper_relative (g h : Coord) :
    toPaper (relative g h) = paperRelative (toPaper g) (toPaper h) := by
  simp only [relative, toPaper_mul, toPaper_inv, paperRelative]

theorem toPaper_X (a : ℤ) : toPaper (X a) = ((a : ℝ), 0, 0) := by
  simp [toPaper, X]

theorem toPaper_Y (a : ℤ) : toPaper (Y a) = (0, (a : ℝ), 0) := by
  simp [toPaper, Y]

def dilate (h : ℤ) (g : Coord) : Coord := ⟨h * g.x, h * g.y, (h * h) * g.m⟩

@[simp] theorem dilate_one (g : Coord) : dilate 1 g = g := by
  apply Coord.ext_coords <;> simp [dilate]

theorem dilate_mul (h : ℤ) (g g' : Coord) :
    dilate h (mul g g') = mul (dilate h g) (dilate h g') := by
  apply Coord.ext_coords <;> simp [dilate, mul] <;> ring

theorem dilate_relative (h : ℤ) (g g' : Coord) :
    relative (dilate h g) (dilate h g') = dilate h (relative g g') := by
  apply Coord.ext_coords <;> simp [dilate, relative_coords] <;> ring

/-- Exact shear before dividing the central coordinate. -/
def sheared (h : ℤ) (g : Coord) : ℤ :=
  g.m + (h * (g.y / h)) * (g.x - h * (g.x / h))

def roundIndex (h : ℤ) (g : Coord) : Coord :=
  ⟨g.x / h, g.y / h, sheared h g / (h * h)⟩

def roundCenter (h : ℤ) (g : Coord) : Coord := dilate h (roundIndex h g)

def remainders (h : ℤ) (g : Coord) : Coord :=
  ⟨g.x % h, g.y % h, sheared h g % (h * h)⟩

private theorem sub_mul_ediv (a b : ℤ) : a - b * (a / b) = a % b := by
  have he := Int.emod_add_mul_ediv a b
  linarith only [he]

theorem round_relative (h : ℤ) (g : Coord) :
    relative (roundCenter h g) g = remainders h g := by
  apply Coord.ext_coords
  · simpa only [relative_x, roundCenter, roundIndex, dilate, remainders] using
      sub_mul_ediv g.x h
  · simpa only [relative_y, roundCenter, roundIndex, dilate, remainders] using
      sub_mul_ediv g.y h
  · calc
      (relative (roundCenter h g) g).m =
          sheared h g - (h * h) * (sheared h g / (h * h)) := by
        simp only [relative_m, roundCenter, roundIndex, dilate]
        unfold sheared
        ring
      _ = (remainders h g).m := sub_mul_ediv (sheared h g) (h * h)

def InNearBox (h : ℤ) (g : Coord) : Prop :=
  (0 ≤ g.x ∧ g.x < h) ∧ (0 ≤ g.y ∧ g.y < h) ∧
    (0 ≤ g.m ∧ g.m < h * h)

theorem round_relative_inNearBox {h : ℤ} (hh : 0 < h) (g : Coord) :
    InNearBox h (relative (roundCenter h g) g) := by
  rw [round_relative]
  change (0 ≤ g.x % h ∧ g.x % h < h) ∧ (0 ≤ g.y % h ∧ g.y % h < h) ∧
    (0 ≤ sheared h g % (h * h) ∧ sheared h g % (h * h) < h * h)
  have hsq : 0 < h * h := mul_pos hh hh
  exact ⟨⟨Int.emod_nonneg _ (ne_of_gt hh), Int.emod_lt_of_pos _ hh⟩,
    ⟨Int.emod_nonneg _ (ne_of_gt hh), Int.emod_lt_of_pos _ hh⟩,
    ⟨Int.emod_nonneg _ (ne_of_gt hsq), Int.emod_lt_of_pos _ hsq⟩⟩

theorem roundCenter_one (g : Coord) : roundCenter 1 g = g := by
  apply Coord.ext_coords <;> simp [roundCenter, roundIndex, dilate, sheared]

def colorMod : ℤ := 262144

def color (g : Coord) : Coord :=
  ⟨g.x % colorMod, g.y % colorMod, g.m % colorMod⟩

private theorem natAbs_big_of_same_mod {a b : ℤ}
    (hc : a % colorMod = b % colorMod) (hne : a ≠ b) :
    colorMod.natAbs ≤ (a - b).natAbs := by
  have hd : colorMod ∣ a - b :=
    Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hc)
  apply Nat.le_of_not_gt
  intro hl
  exact hne (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hl))

theorem sameColor_coord_sep (h : ℕ) {g g' : Coord}
    (hc : color g = color g') (hne : g ≠ g') :
    h * colorMod.natAbs ≤ (relative (dilate (h : ℤ) g) (dilate (h : ℤ) g')).x.natAbs ∨
    h * colorMod.natAbs ≤ (relative (dilate (h : ℤ) g) (dilate (h : ℤ) g')).y.natAbs ∨
    h * h * colorMod.natAbs ≤ (relative (dilate (h : ℤ) g) (dilate (h : ℤ) g')).m.natAbs := by
  have hcx : g'.x % colorMod = g.x % colorMod := (congrArg Coord.x hc).symm
  have hcy : g'.y % colorMod = g.y % colorMod := (congrArg Coord.y hc).symm
  have hcm : g'.m % colorMod = g.m % colorMod := (congrArg Coord.m hc).symm
  simp only [dilate_relative]
  by_cases hx : g.x = g'.x
  · by_cases hy : g.y = g'.y
    · have hm : g'.m ≠ g.m := by
        intro hm
        exact hne (Coord.ext_coords hx hy hm.symm)
      right
      right
      simpa only [dilate, relative_m, hx, sub_self, mul_zero, add_zero,
        Int.natAbs_mul, Int.natAbs_natCast] using
        Nat.mul_le_mul_left (h * h) (natAbs_big_of_same_mod hcm hm)
    · right
      left
      simpa only [dilate, relative_y, Int.natAbs_mul, Int.natAbs_natCast] using
        Nat.mul_le_mul_left h (natAbs_big_of_same_mod hcy (fun he : g'.y = g.y => hy (Eq.symm he)))
  · left
    simpa only [dilate, relative_x, Int.natAbs_mul, Int.natAbs_natCast] using
      Nat.mul_le_mul_left h (natAbs_big_of_same_mod hcx (fun he : g'.x = g.x => hx (Eq.symm he)))

def dyadic (i : ℕ) : ℕ := 2 ^ i

def width (i : ℕ) : ℕ := 2 ^ (i - 7)

theorem width_pos (i : ℕ) : 0 < width i := Nat.two_pow_pos _

theorem width_one_of_lt {i : ℕ} (hi : i < 7) : width i = 1 := by
  simp [width, Nat.sub_eq_zero_of_le (Nat.le_of_lt hi)]

theorem dyadic_eq_128_width {i : ℕ} (hi : 7 ≤ i) :
    dyadic i = 128 * width i := by
  unfold dyadic width
  calc
    (2 : ℕ) ^ i = 2 ^ ((i - 7) + 7) := by rw [Nat.sub_add_cancel hi]
    _ = 128 * 2 ^ (i - 7) := by rw [pow_add, Nat.mul_comm]; norm_num

theorem dyadic_le_128_width (i : ℕ) : dyadic i ≤ 128 * width i := by
  by_cases hi : 7 ≤ i
  · exact le_of_eq (dyadic_eq_128_width hi)
  · have hlt : i < 7 := by omega
    rw [width_one_of_lt hlt, Nat.mul_one]
    have hb : (2 : ℕ) ^ i ≤ 2 ^ 7 :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_of_lt hlt)
    simpa [dyadic] using hb

theorem sameColor_scale_sep (i : ℕ) {g g' : Coord}
    (hc : color g = color g') (hne : g ≠ g') :
    let h : ℤ := (width i : ℤ)
    let r := relative (dilate h g) (dilate h g')
    4 * dyadic i ≤ r.x.natAbs ∨ 4 * dyadic i ≤ r.y.natAbs ∨
      (4 * dyadic i) * (4 * dyadic i) ≤ r.m.natAbs := by
  dsimp only
  have hu : 4 * dyadic i ≤ 512 * width i := by
    have hu' := Nat.mul_le_mul_left 4 (dyadic_le_128_width i)
    calc
      4 * dyadic i ≤ 4 * (128 * width i) := hu'
      _ = 512 * width i := by ring
  have hh : 512 * width i ≤ width i * colorMod.natAbs := by
    calc
      512 * width i = width i * 512 := Nat.mul_comm _ _
      _ ≤ width i * colorMod.natAbs :=
        Nat.mul_le_mul_left _ (by norm_num [colorMod])
  have hsq : (4 * dyadic i) * (4 * dyadic i) ≤ width i * width i * colorMod.natAbs := by
    calc
      (4 * dyadic i) * (4 * dyadic i) ≤ (512 * width i) * (512 * width i) :=
        Nat.mul_le_mul hu hu
      _ = width i * width i * colorMod.natAbs := by norm_num [colorMod]; ring
  rcases sameColor_coord_sep (width i) hc hne with hx | hy | hm
  · exact Or.inl (le_trans (le_trans hu hh) hx)
  · exact Or.inr (Or.inl (le_trans (le_trans hu hh) hy))
  · exact Or.inr (Or.inr (le_trans hsq hm))

/-- Every residue triple with coordinates in the standard interval is attained. -/
theorem color_id_of_inRange (g : Coord)
    (hx : 0 ≤ g.x ∧ g.x < colorMod) (hy : 0 ≤ g.y ∧ g.y < colorMod)
    (hm : 0 ≤ g.m ∧ g.m < colorMod) : color g = g := by
  apply Coord.ext_coords
  · exact Int.emod_eq_of_lt hx.1 hx.2
  · exact Int.emod_eq_of_lt hy.1 hy.2
  · exact Int.emod_eq_of_lt hm.1 hm.2

def InCoset (i : ℕ) (c x : Coord) : Prop :=
  ∃ a : Coord, color a = c ∧ dilate (width i : ℤ) a = x

theorem round_inCoset (i : ℕ) (g : Coord) :
    InCoset i (color (roundIndex (width i : ℤ) g)) (roundCenter (width i : ℤ) g) :=
  ⟨_, rfl, rfl⟩

theorem coset_nonempty_of_inRange (i : ℕ) (c : Coord)
    (hx : 0 ≤ c.x ∧ c.x < colorMod) (hy : 0 ≤ c.y ∧ c.y < colorMod)
    (hm : 0 ≤ c.m ∧ c.m < colorMod) : ∃ x, InCoset i c x :=
  ⟨dilate (width i : ℤ) c, c, color_id_of_inRange c hx hy hm, rfl⟩

end ActaA5Coordinates
