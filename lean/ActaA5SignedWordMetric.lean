module

public import ActaA5Coordinates
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

/-! Exact four-letter word convention for the Acta A.5 counterexample.
    Coordinate-source draft only; not compiled. -/

@[expose] public section

namespace ActaA5SignedWord
open ActaA5Coordinates

inductive Letter
  | xp | xn | yp | yn
  deriving DecidableEq

def flip : Letter → Letter
  | .xp => .xn
  | .xn => .xp
  | .yp => .yn
  | .yn => .yp

def scaled (l : Letter) (t : ℤ) : Coord :=
  match l with
  | .xp => X t
  | .xn => X (-t)
  | .yp => Y t
  | .yn => Y (-t)

def letterPoint (l : Letter) : Coord := scaled l 1

def wordPoint : List Letter → Coord
  | [] => one
  | l :: w => mul (letterPoint l) (wordPoint w)

def «repeat» (l : Letter) : ℕ → List Letter
  | 0 => []
  | n + 1 => l :: «repeat» l n

def inverseWord : List Letter → List Letter
  | [] => []
  | l :: w => inverseWord w ++ [flip l]

@[simp] theorem wordPoint_nil : wordPoint [] = one := rfl

@[simp] theorem wordPoint_single (l : Letter) : wordPoint [l] = letterPoint l := by
  simp [wordPoint]

@[simp] theorem wordPoint_append (w v : List Letter) :
    wordPoint (w ++ v) = mul (wordPoint w) (wordPoint v) := by
  induction w with
  | nil => simp
  | cons l w ih =>
      simp [wordPoint, ih, ActaA5Coordinates.mul_assoc]

@[simp] theorem length_repeat (l : Letter) (n : ℕ) : («repeat» l n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [«repeat», ih]

private theorem scaled_zero (l : Letter) : scaled l 0 = one := by
  cases l <;> simp [scaled]

private theorem scaled_succ (l : Letter) (t : ℤ) :
    mul (letterPoint l) (scaled l t) = scaled l (t + 1) := by
  cases l <;> apply Coord.ext_coords <;>
    simp [letterPoint, scaled, mul, X, Y] <;> ring

@[simp] theorem wordPoint_repeat (l : Letter) (n : ℕ) :
    wordPoint («repeat» l n) = scaled l (n : ℤ) := by
  induction n with
  | zero => exact (scaled_zero l).symm
  | succ n ih =>
      simpa only [«repeat», wordPoint, ih, Int.natCast_succ] using scaled_succ l (n : ℤ)

@[simp] theorem letterPoint_flip (l : Letter) :
    letterPoint (flip l) = inv (letterPoint l) := by
  cases l <;> apply Coord.ext_coords <;>
    norm_num [letterPoint, flip, scaled, inv, X, Y]

@[simp] theorem length_inverseWord (w : List Letter) :
    (inverseWord w).length = w.length := by
  induction w with
  | nil => rfl
  | cons l w ih => simp [inverseWord, ih]

@[simp] theorem wordPoint_inverseWord (w : List Letter) :
    wordPoint (inverseWord w) = inv (wordPoint w) := by
  induction w with
  | nil => simp [inverseWord]
  | cons l w ih => simp [inverseWord, wordPoint, ih, inv_mul_rev]

def commWord (w v : List Letter) : List Letter :=
  ((w ++ v) ++ inverseWord w) ++ inverseWord v

@[simp] theorem wordPoint_commWord (w v : List Letter) :
    wordPoint (commWord w v) = comm (wordPoint w) (wordPoint v) := by
  unfold ActaA5Coordinates.comm; simp only [commWord, wordPoint_append, wordPoint_inverseWord]

@[simp] theorem length_commWord (w v : List Letter) :
    (commWord w v).length = 2 * (w.length + v.length) := by
  simp only [commWord, List.length_append, length_inverseWord]
  omega

def xWord (a : ℤ) : List Letter := «repeat» .xp a.toNat ++ «repeat» .xn (-a).toNat
def yWord (a : ℤ) : List Letter := «repeat» .yp a.toNat ++ «repeat» .yn (-a).toNat

@[simp] theorem wordPoint_xWord (a : ℤ) : wordPoint (xWord a) = X a := by
  simp only [xWord, wordPoint_append, wordPoint_repeat, scaled, mul_X]
  rw [← sub_eq_add_neg, Int.toNat_sub_toNat_neg]

@[simp] theorem wordPoint_yWord (a : ℤ) : wordPoint (yWord a) = Y a := by
  simp only [yWord, wordPoint_append, wordPoint_repeat, scaled, mul_Y]
  rw [← sub_eq_add_neg, Int.toNat_sub_toNat_neg]

theorem word_generated (g : Coord) : ∃ w : List Letter, wordPoint w = g := by
  refine ⟨(xWord g.x ++ yWord g.y) ++ commWord (xWord g.m) (yWord 1), ?_⟩
  have he : mul (mul (X g.x) (Y g.y)) (Z g.m) = g := by
    cases g with
    | mk a b m => exact XYZ a b m
  simp only [wordPoint_append, wordPoint_xWord, wordPoint_yWord,
    wordPoint_commWord, comm_X_Y, Int.mul_one]; exact he

private theorem letterPoint_bounds (l : Letter) :
    (letterPoint l).x.natAbs ≤ 1 ∧ (letterPoint l).y.natAbs ≤ 1 ∧
      (letterPoint l).m = 0 := by
  cases l <;> norm_num [letterPoint, scaled, X, Y, Int.natAbs_neg]

theorem wordPoint_bounds (w : List Letter) :
    (wordPoint w).x.natAbs ≤ w.length ∧ (wordPoint w).y.natAbs ≤ w.length ∧
      (wordPoint w).m.natAbs ≤ w.length * w.length := by
  induction w with
  | nil => simp [wordPoint, one]
  | cons l w ih =>
      rcases ih with ⟨hx, hy, hm⟩
      rcases letterPoint_bounds l with ⟨lx, ly, lm⟩
      change
        ((letterPoint l).x + (wordPoint w).x).natAbs ≤ w.length + 1 ∧
        ((letterPoint l).y + (wordPoint w).y).natAbs ≤ w.length + 1 ∧
        ((letterPoint l).m + (wordPoint w).m -
          (letterPoint l).y * (wordPoint w).x).natAbs ≤
          (w.length + 1) * (w.length + 1)
      refine ⟨?_, ?_, ?_⟩
      · exact (Int.natAbs_add_le _ _).trans (by omega)
      · exact (Int.natAbs_add_le _ _).trans (by omega)
      · rw [lm, zero_add]
        have hprod : ((letterPoint l).y * (wordPoint w).x).natAbs ≤ w.length := by
          rw [Int.natAbs_mul]
          calc
            _ ≤ 1 * w.length := Nat.mul_le_mul ly hx
            _ = w.length := Nat.one_mul _
        calc
          _ ≤ (wordPoint w).m.natAbs +
              ((letterPoint l).y * (wordPoint w).x).natAbs := Int.natAbs_sub_le _ _
          _ ≤ w.length * w.length + w.length := Nat.add_le_add hm hprod
          _ = w.length * (w.length + 1) := by ring
          _ ≤ (w.length + 1) * (w.length + 1) :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)

def boxWord (h a b m : ℕ) : List Letter :=
  («repeat» .xp a ++ «repeat» .yp b) ++
    (commWord («repeat» .xp h) («repeat» .yp (m / h)) ++
      commWord («repeat» .xp (m % h)) («repeat» .yp 1))

theorem wordPoint_boxWord (h a b m : ℕ) :
    wordPoint (boxWord h a b m) = ⟨a, b, m⟩ := by
  have hn : h * (m / h) + m % h = m := by
    simpa only [Nat.add_comm] using Nat.mod_add_div m h
  have hz : (h : ℤ) * ((m / h : ℕ) : ℤ) + ((m % h : ℕ) : ℤ) = (m : ℤ) := by
    exact_mod_cast hn
  calc
    wordPoint (boxWord h a b m) =
        mul (mul (X (a : ℤ)) (Y (b : ℤ)))
          (Z ((h : ℤ) * ((m / h : ℕ) : ℤ) + ((m % h : ℕ) : ℤ))) := by
      simp only [boxWord, wordPoint_append, wordPoint_commWord, wordPoint_repeat, scaled, comm_X_Y, Int.natCast_one, Int.mul_one, mul_Z]
    _ = ⟨a, b, m⟩ := by rw [hz, XYZ]

theorem length_boxWord_le {h a b m : ℕ} (hh : 0 < h)
    (ha : a < h) (hb : b < h) (hm : m < h * h) :
    (boxWord h a b m).length ≤ 8 * h := by
  have hdiv : m / h < h := (Nat.div_lt_iff_lt_mul hh).mpr hm
  have hmod : m % h < h := Nat.mod_lt _ hh
  simp only [boxWord, List.length_append, length_commWord, length_repeat]
  omega

theorem nearBox_word {h : ℕ} (hh : 0 < h) {g : Coord}
    (hg : InNearBox (h : ℤ) g) :
    ∃ w : List Letter, wordPoint w = g ∧ w.length ≤ 8 * h := by
  rcases hg with ⟨⟨hx0, hx⟩, ⟨hy0, hy⟩, ⟨hm0, hm⟩⟩
  have hx' : g.x.toNat < h := (Int.toNat_lt hx0).mpr hx
  have hy' : g.y.toNat < h := (Int.toNat_lt hy0).mpr hy
  have hm' : g.m.toNat < h * h := (Int.toNat_lt hm0).mpr
    (by simpa [Int.natCast_mul] using hm)
  refine ⟨boxWord h g.x.toNat g.y.toNat g.m.toNat, ?_,
    length_boxWord_le hh hx' hy' hm'⟩
  rw [wordPoint_boxWord]
  exact Coord.ext_coords (Int.toNat_of_nonneg hx0) (Int.toNat_of_nonneg hy0)
    (Int.toNat_of_nonneg hm0)

theorem exists_length (g : Coord) :
    ∃ n : ℕ, ∃ w : List Letter, w.length = n ∧ wordPoint w = g := by
  obtain ⟨w, hw⟩ := word_generated g
  exact ⟨w.length, w, rfl, hw⟩

noncomputable def wordLength (g : Coord) : ℕ := by
  classical
  exact Nat.find (exists_length g)

theorem wordLength_witness (g : Coord) :
    ∃ w : List Letter, w.length = wordLength g ∧ wordPoint w = g := by
  classical
  exact Nat.find_spec (exists_length g)

theorem wordLength_le_of_word {g : Coord} {w : List Letter} (hw : wordPoint w = g) :
    wordLength g ≤ w.length := by
  classical
  exact Nat.find_min' (exists_length g) ⟨w, rfl, hw⟩

@[simp] theorem wordLength_one : wordLength one = 0 :=
  Nat.le_zero.mp (wordLength_le_of_word (w := []) rfl)

theorem wordLength_eq_zero_iff (g : Coord) : wordLength g = 0 ↔ g = one := by
  constructor
  · intro h
    obtain ⟨w, hlen, hw⟩ := wordLength_witness g
    have he : w = [] := by
      cases w with
      | nil => rfl
      | cons l v => simp [h] at hlen
    simpa only [he, wordPoint_nil] using hw.symm
  · rintro rfl
    exact wordLength_one

theorem wordLength_mul_le (g g' : Coord) :
    wordLength (mul g g') ≤ wordLength g + wordLength g' := by
  obtain ⟨w, hlen, hw⟩ := wordLength_witness g
  obtain ⟨v, hlen', hv⟩ := wordLength_witness g'
  calc
    _ ≤ (w ++ v).length := wordLength_le_of_word (by rw [wordPoint_append, hw, hv])
    _ = _ := by simp [hlen, hlen']

private theorem wordLength_inv_le (g : Coord) : wordLength (inv g) ≤ wordLength g := by
  obtain ⟨w, hlen, hw⟩ := wordLength_witness g
  calc
    _ ≤ (inverseWord w).length := wordLength_le_of_word (by rw [wordPoint_inverseWord, hw])
    _ = _ := by simp [hlen]

@[simp] theorem wordLength_inv (g : Coord) : wordLength (inv g) = wordLength g := by
  apply le_antisymm (wordLength_inv_le g)
  simpa only [inv_inv] using wordLength_inv_le (inv g)

theorem wordLength_bounds (g : Coord) :
    g.x.natAbs ≤ wordLength g ∧ g.y.natAbs ≤ wordLength g ∧
      g.m.natAbs ≤ wordLength g * wordLength g := by
  obtain ⟨w, hlen, hw⟩ := wordLength_witness g
  simpa only [hlen, hw] using wordPoint_bounds w

noncomputable def wordDist (g h : Coord) : ℕ := wordLength (relative g h)

@[simp] theorem wordDist_self (g : Coord) : wordDist g g = 0 := by
  simp [wordDist]

theorem wordDist_eq_zero_iff (g h : Coord) : wordDist g h = 0 ↔ g = h := by
  unfold wordDist
  rw [wordLength_eq_zero_iff, relative_eq_one_iff]

theorem wordDist_comm (g h : Coord) : wordDist g h = wordDist h g := by
  symm
  unfold wordDist
  rw [relative_reverse g h, wordLength_inv]

theorem wordDist_triangle (f g h : Coord) :
    wordDist f h ≤ wordDist f g + wordDist g h := by
  unfold wordDist
  rw [← relative_trans f g h]
  exact wordLength_mul_le _ _

theorem wordDist_left (a g h : Coord) :
    wordDist (mul a g) (mul a h) = wordDist g h := by
  unfold wordDist
  rw [relative_left]

noncomputable def wordBall (n : ℕ) : Set Coord := {g | wordDist one g ≤ n}

theorem mem_wordBall_iff (n : ℕ) (g : Coord) :
    g ∈ wordBall n ↔ ∃ w : List Letter, w.length ≤ n ∧ wordPoint w = g := by
  have ho : wordDist one g = wordLength g := by simp [wordDist, relative]
  change wordDist one g ≤ n ↔ _
  rw [ho]
  constructor
  · intro h
    obtain ⟨w, hl, hw⟩ := wordLength_witness g
    exact ⟨w, by simpa only [hl] using h, hw⟩
  · rintro ⟨w, hl, hw⟩
    exact (wordLength_le_of_word hw).trans hl

noncomputable def paperLetter : Letter → PaperCoord
  | .xp => (1, 0, 0)
  | .xn => (-1, 0, 0)
  | .yp => (0, 1, 0)
  | .yn => (0, -1, 0)

noncomputable def paperWord : List Letter → PaperCoord
  | [] => (0, 0, 0)
  | l :: w => paperMul (paperLetter l) (paperWord w)

theorem toPaper_letterPoint (l : Letter) :
    toPaper (letterPoint l) = paperLetter l := by
  cases l <;> norm_num [letterPoint, scaled, toPaper, paperLetter, X, Y]

theorem toPaper_wordPoint (w : List Letter) : toPaper (wordPoint w) = paperWord w := by
  induction w with
  | nil => norm_num [wordPoint, toPaper, one, paperWord]
  | cons l w ih => simp [wordPoint, paperWord, toPaper_mul, toPaper_letterPoint, ih]

/-- Pairwise word thresholds agree in the paper and signed normal charts. -/
theorem paperPairWords_iff (g h : Coord) (n : ℕ) :
    (∃ w : List Letter, w.length ≤ n ∧
      paperWord w = paperRelative (toPaper g) (toPaper h)) ↔ wordDist g h ≤ n := by
  rw [← toPaper_relative g h]
  constructor
  · rintro ⟨w, hlen, hp⟩
    have he : wordPoint w = relative g h :=
      toPaper_injective ((toPaper_wordPoint w).trans hp)
    exact (wordLength_le_of_word he).trans hlen
  · intro hd
    obtain ⟨w, hlen, hp⟩ := wordLength_witness (relative g h)
    exact ⟨w, by simpa only [wordDist, hlen] using hd,
      (toPaper_wordPoint w).symm.trans (congrArg toPaper hp)⟩

noncomputable def paperClosedBall (n : ℕ) : Set PaperCoord :=
  {p | ∃ w : List Letter, w.length ≤ n ∧ paperWord w = p}

theorem paperClosedBall_eq_image (n : ℕ) :
    toPaper '' wordBall n = paperClosedBall n := by
  ext p
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨w, hl, hw⟩ := (mem_wordBall_iff n g).mp hg
    change ∃ w : List Letter, w.length ≤ n ∧ paperWord w = toPaper g
    exact ⟨w, hl, (toPaper_wordPoint w).symm.trans (congrArg toPaper hw)⟩
  · intro hp
    change ∃ w : List Letter, w.length ≤ n ∧ paperWord w = p at hp
    obtain ⟨w, hl, hw⟩ := hp
    exact ⟨wordPoint w, (mem_wordBall_iff n (wordPoint w)).mpr ⟨w, hl, rfl⟩,
      (toPaper_wordPoint w).trans hw⟩

theorem roundCenter_close (i : ℕ) (g : Coord) :
    16 * wordDist (roundCenter (width i : ℤ) g) g ≤ dyadic i := by
  by_cases hi : 7 ≤ i
  · have hh : 0 < width i := width_pos i
    have hhi : 0 < (width i : ℤ) := by exact_mod_cast hh
    obtain ⟨w, hw, hl⟩ := nearBox_word hh (round_relative_inNearBox hhi g)
    have hd : wordDist (roundCenter (width i : ℤ) g) g ≤ 8 * width i :=
      (wordLength_le_of_word hw).trans hl
    rw [dyadic_eq_128_width hi]
    omega
  · have hlt : i < 7 := by omega
    rw [width_one_of_lt hlt]
    change 16 * wordDist (roundCenter 1 g) g ≤ dyadic i
    simp [roundCenter_one]

theorem sameColor_wordDist_far (i : ℕ) {g g' : Coord}
    (hc : color g = color g') (hne : g ≠ g') :
    4 * dyadic i ≤ wordDist (dilate (width i : ℤ) g) (dilate (width i : ℤ) g') := by
  let r := relative (dilate (width i : ℤ) g) (dilate (width i : ℤ) g')
  change 4 * dyadic i ≤ wordLength r
  rcases wordLength_bounds r with ⟨hx, hy, hm⟩
  have hs : 4 * dyadic i ≤ r.x.natAbs ∨ 4 * dyadic i ≤ r.y.natAbs ∨
      (4 * dyadic i) * (4 * dyadic i) ≤ r.m.natAbs := sameColor_scale_sep i hc hne
  rcases hs with h | h | h
  · exact h.trans hx
  · exact h.trans hy
  · apply Nat.le_of_not_gt
    intro hlt
    have hsquare : wordLength r ^ 2 < (4 * dyadic i) ^ 2 :=
      Nat.pow_lt_pow_left hlt (by decide : (2 : ℕ) ≠ 0)
    rw [pow_two, pow_two] at hsquare
    exact (Nat.not_lt_of_ge (h.trans hm)) hsquare

theorem sameCoset_wordDist_far (i : ℕ) (c : Coord) {g g' : Coord}
    (hg : InCoset i c g) (hg' : InCoset i c g') (hne : g ≠ g') :
    4 * dyadic i ≤ wordDist g g' := by
  obtain ⟨a, hca, rfl⟩ := hg
  obtain ⟨a', hca', rfl⟩ := hg'
  apply sameColor_wordDist_far i (hca.trans hca'.symm)
  intro he
  exact hne (congrArg (dilate (width i : ℤ)) he)

end ActaA5SignedWord
