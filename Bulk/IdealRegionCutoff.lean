-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Bulk.LowDefs

/-!
# A partition of unity on the grid, and smooth cutoffs

The function `bump` is one at the origin and vanishes at distance one from it, and its integer
translates add up to one. A cutoff interpolates the values `0` and `1` given at the corners of the
boxes.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Bulk.IdealRegion

/-- A smooth function with support in `[-1,1]` whose integer translates add up to one. -/
def bump (s : ℝ) : ℝ := Real.smoothTransition (1 + s) - Real.smoothTransition s

theorem contDiff_bump : ContDiff ℝ 1 bump := by
  have h : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  unfold bump
  exact (h.comp (contDiff_const.add contDiff_id)).sub h

theorem bump_nonneg (s : ℝ) : 0 ≤ bump s :=
  sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))

theorem bump_le_one (s : ℝ) : bump s ≤ 1 := by
  have h1 := Real.smoothTransition.le_one (1 + s)
  have h2 := Real.smoothTransition.nonneg s
  unfold bump; linarith

theorem bump_eq_zero {s : ℝ} (hs : 1 ≤ |s|) : bump s = 0 := by
  unfold bump
  rcases le_abs'.1 hs with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le h, sub_self]

theorem bump_add_bump {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : bump s + bump (s - 1) = 1 := by
  unfold bump
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 + s),
    Real.smoothTransition.zero_of_nonpos (by linarith : s - 1 ≤ 0),
    show 1 + (s - 1) = s by ring]
  ring

theorem exists_lipschitz_bump : ∃ K : NNReal, LipschitzWith K bump := by
  refine contDiff_bump.lipschitzWith_of_hasCompactSupport (n := 1) ?_ one_ne_zero
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) ?_
  intro s hs
  by_contra h
  refine hs (bump_eq_zero ?_)
  rw [mem_Icc, ← abs_le] at h
  exact (not_le.1 h).le

/-- The interpolation of values given at the points of `ℤ²`. -/
def interp (g : (Fin 3 → ℤ) → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  ∑' m : Fin 3 → ℤ, g m * ∏ i, bump (y i - m i)

def corners (y : Fin 3 → ℝ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun i => ({⌊y i⌋,⌊y i⌋ + 1} : Finset ℤ))

theorem bump_sub_floor {s : ℝ} {m : ℤ} (hm : m ∉ ({⌊s⌋, ⌊s⌋ + 1} : Finset ℤ)) :
    bump (s - m) = 0 := by
  refine bump_eq_zero ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  have h1 := Int.floor_le s
  have h2 := Int.lt_floor_add_one s
  rcases lt_or_gt_of_ne hm.1 with h | h
  · have h3 : (m : ℝ) + 1 ≤ ⌊s⌋ := by exact_mod_cast h
    exact le_abs.2 (Or.inl (by linarith))
  · have h4 : ⌊s⌋ + 2 ≤ m := by omega
    have h3 : (⌊s⌋ : ℝ) + 2 ≤ m := by exact_mod_cast h4
    exact le_abs.2 (Or.inr (by linarith))

theorem interp_eq (g : (Fin 3 → ℤ) → ℝ) (y : Fin 3 → ℝ) :
    interp g y = ∑ m ∈ corners y, g m * ∏ i, bump (y i - m i) := by
  refine tsum_eq_sum fun m hm => ?_
  rw [corners,Fintype.mem_piFinset] at hm
  obtain ⟨i,hi⟩ := not_forall.mp hm
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (bump_sub_floor hi),mul_zero]

theorem sum_bump (s : ℝ) : ∑ m ∈ ({⌊s⌋, ⌊s⌋ + 1} : Finset ℤ), bump (s - m) = 1 := by
  rw [Finset.sum_pair (by omega)]
  have h1 := Int.floor_le s
  have h2 := Int.lt_floor_add_one s
  have := bump_add_bump (s := s - ⌊s⌋) (by linarith) (by linarith)
  rw [← this]
  push_cast
  congr 2
  ring

theorem sum_bump_cube (y : Fin 3 → ℝ) :
    ∑ m ∈ corners y, ∏ i, bump (y i - m i) = 1 := by
  unfold corners
  rw [← Finset.prod_univ_sum (fun i => ({⌊y i⌋,⌊y i⌋+1} : Finset ℤ)) (fun i x => bump (y i - x))]
  simp only [sum_bump,Finset.prod_const_one]

theorem interp_nonneg {g : (Fin 3 → ℤ) → ℝ} (h0 : ∀ m, 0 ≤ g m) (y : Fin 3 → ℝ) : 0 ≤ interp g y :=
  tsum_nonneg fun m => mul_nonneg (h0 m) (Finset.prod_nonneg fun _ _ => bump_nonneg _)

theorem interp_le_one {g : (Fin 3 → ℤ) → ℝ} (h1 : ∀ m, g m ≤ 1) (y : Fin 3 → ℝ) : interp g y ≤ 1 := by
  rw [interp_eq, ← sum_bump_cube y]
  exact Finset.sum_le_sum fun m _ =>
    mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => bump_nonneg _) (h1 m)

theorem interp_eq_const {g : (Fin 3 → ℤ) → ℝ} {c : ℝ} {y : Fin 3 → ℝ}
    (h : ∀ m : Fin 3 → ℤ, (∀ i, m i = ⌊y i⌋ ∨ m i = ⌊y i⌋ + 1) → g m = c) :
    interp g y = c := by
  rw [interp_eq]
  calc _ = ∑ m ∈ corners y, c * ∏ i, bump (y i - m i) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [corners,Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rw [h m hm]
    _ = c := by rw [← Finset.mul_sum, sum_bump_cube, mul_one]

def window (y : Fin 3 → ℝ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (⌊y i⌋ - 2) (⌊y i⌋ + 3)

theorem card_window (y : Fin 3 → ℝ) : (window y).card = 216 := by
  have e (i : Fin 3) : ⌊y i⌋ + 3 + 1 - (⌊y i⌋ - 2) = 6 := by ring
  simp [window,Fintype.card_piFinset,Int.card_Icc,e]

theorem bump_sub_window {s s' : ℝ} (h : |s' - s| < 1) {m : ℤ}
    (hm : m ∉ Finset.Icc (⌊s⌋ - 2) (⌊s⌋ + 3)) : bump (s' - m) = 0 := by
  refine bump_eq_zero ?_
  have h1 := Int.floor_le s
  have h2 := Int.lt_floor_add_one s
  obtain ⟨h3, h4⟩ := abs_lt.1 h
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
  rcases hm with hm | hm
  · have h5 : m + 3 ≤ ⌊s⌋ := by omega
    have h6 : (m : ℝ) + 3 ≤ ⌊s⌋ := by exact_mod_cast h5
    exact le_abs.2 (Or.inl (by linarith))
  · have h5 : ⌊s⌋ + 4 ≤ m := by omega
    have h6 : (⌊s⌋ : ℝ) + 4 ≤ m := by exact_mod_cast h5
    exact le_abs.2 (Or.inr (by linarith))

theorem interp_eq_window (g : (Fin 3 → ℤ) → ℝ) {y y' : Fin 3 → ℝ} (h : ∀ i, |y' i - y i| < 1) :
    interp g y' = ∑ m ∈ window y, g m * ∏ i, bump (y' i - m i) := by
  refine tsum_eq_sum fun m hm => ?_
  rw [window,Fintype.mem_piFinset] at hm
  obtain ⟨i,hi⟩ := not_forall.mp hm
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (bump_sub_window (h i) hi),mul_zero]

theorem eventually_window (y : Fin 3 → ℝ) : ∀ᶠ y' in 𝓝 y, ∀ i, |y' i - y i| < 1 := by
  refine Filter.eventually_all.mpr fun i => ?_
  exact (show Continuous fun y' : Fin 3 → ℝ => |y' i - y i| by fun_prop).continuousAt.eventually_lt_const
    (by simp)

theorem contDiff_interp (g : (Fin 3 → ℤ) → ℝ) : ContDiff ℝ 1 (interp g) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  have h : ContDiff ℝ 1 fun y' : Fin 3 → ℝ =>
      ∑ m ∈ window y, g m * ∏ i, bump (y' i - m i) := by
    refine ContDiff.sum fun m _ => contDiff_const.mul ?_
    simp only [Fin.prod_univ_three]
    have := contDiff_bump
    fun_prop
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [eventually_window y] with y' hy'
  exact interp_eq_window g hy'

lemma product_dist {a b c d : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a*b-c*d| ≤ |a-c| + |b-d| := by
  rw [show a*b-c*d = (a-c)*b + c*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb)
    (mul_le_of_le_one_left (abs_nonneg _) hc)

theorem interp_sub_le {K : NNReal} (hK : LipschitzWith K bump) {g : (Fin 3 → ℤ) → ℝ}
    (h0 : ∀ m, 0 ≤ g m) (h1 : ∀ m, g m ≤ 1) {y y' : Fin 3 → ℝ}
    (hy : ∀ i, |y' i - y i| < 1) {D : ℝ} (hd : ∀ i, |y' i - y i| ≤ D) :
    |interp g y' - interp g y| ≤ 648 * K * D := by
  rw [interp_eq_window g hy, interp_eq_window g (y := y) (y' := y) (by simp),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ s, |bump s| ≤ 1 := fun s => abs_le.2 ⟨by linarith [bump_nonneg s], bump_le_one s⟩
  have hl i (m : ℤ) : |bump (y' i - m) - bump (y i - m)| ≤ K * D := by
    have hl := hK.dist_le_mul (y' i - m) (y i - m)
    rw [Real.dist_eq,Real.dist_eq,sub_sub_sub_cancel_right] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (hd i) K.coe_nonneg)
  refine (Finset.sum_le_card_nsmul _ _ (3*K*D) ?_).trans ?_
  · intro m _
    rw [← mul_sub,abs_mul,abs_of_nonneg (h0 m),Fin.prod_univ_three,Fin.prod_univ_three]
    refine (mul_le_of_le_one_left (abs_nonneg _) (h1 m)).trans ?_
    refine (product_dist (hb _) (by rw [abs_mul]; exact mul_le_one₀ (hb _) (abs_nonneg _) (hb _))).trans ?_
    refine (add_le_add ((product_dist (hb _) (hb _)).trans
      (add_le_add (hl _ _) (hl _ _))) (hl _ _)).trans_eq ?_
    ring
  · rw [card_window,nsmul_eq_mul]
    push_cast;exact le_of_eq (by ring)

/-! ### Boxes -/

theorem natAbs_valMinAbs_one_le (k : ℕ) [NeZero k] : (1 : ZMod k).valMinAbs.natAbs ≤ 1 := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  refine (min_le_left _ _).trans ?_
  rcases Nat.lt_or_ge 1 k with h | h
  · haveI : Fact (1 < k) := ⟨h⟩
    rw [ZMod.val_one]
  · exact ((ZMod.val_lt (1 : ZMod k)).trans_le h).le

theorem natAbs_valMinAbs_int_le (k : ℕ) [NeZero k] {n m : ℤ} (h : m = n ∨ m = n + 1) :
    (((m : ZMod k) - n).valMinAbs).natAbs ≤ 1 := by
  rcases h with rfl | rfl
  · simp
  · have : (((n + 1 : ℤ) : ZMod k) - n) = 1 := by push_cast; ring
    rw [this]
    exact natAbs_valMinAbs_one_le k

theorem natAbs_valMinAbs_triangle {k : ℕ} (a b c : ZMod k) :
    (a - c).valMinAbs.natAbs ≤ (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

/-- The box with the lower left corner `m`. -/
def corner (k : ℕ) (m : Fin 3 → ℤ) : Fin 3 → ZMod k := fun i => m i

theorem corner_floor (L : ℝ) (k : ℕ) (x : Space) :
    corner k (fun i => ⌊x i * k / L⌋) = boxOf L k x := rfl

open Classical in
/-- The values at the corners: one at the corners of the set of boxes. -/
def cornerValue {k : ℕ} [NeZero k] (B : Finset (Fin 3 → ZMod k)) (m : Fin 3 → ℤ) : ℝ :=
  if corner k m ∈ boxNear 1 B then 1 else 0

theorem cornerValue_nonneg {k : ℕ} [NeZero k] (B : Finset (Fin 3 → ZMod k)) (m : Fin 3 → ℤ) :
    0 ≤ cornerValue B m := by unfold cornerValue; split_ifs <;> norm_num

theorem cornerValue_le_one {k : ℕ} [NeZero k] (B : Finset (Fin 3 → ZMod k)) (m : Fin 3 → ℤ) :
    cornerValue B m ≤ 1 := by unfold cornerValue; split_ifs <;> norm_num

/-- The cutoff of a set of boxes. -/
def cutoff (L : ℝ) {k : ℕ} [NeZero k] (B : Finset (Fin 3 → ZMod k)) (x : Space) : ℝ :=
  interp (cornerValue B) (fun i => x i * k / L)

theorem cutoff_period {L : ℝ} (hL : 0 < L) {k : ℕ} [NeZero k] (B : Finset (Fin 3 → ZMod k))
    (x : Space) (u : Fin 3 → ℤ) : cutoff L B (x + period L u) = cutoff L B x := by
  unfold cutoff interp
  have h : ∀ i, (x + period L u) i * k / L = x i * k / L + ((u i * k : ℤ) : ℝ) := by
    intro i
    simp only [period, PiLp.add_apply]
    push_cast
    field_simp
  rw [← (Equiv.addRight (fun i => u i * k)).tsum_eq]
  refine tsum_congr fun m => ?_
  simp only [Equiv.coe_addRight]
  congr 1
  · have he : corner k (m + fun i => u i * k) = corner k m := by funext i; simp [corner]
    simp only [cornerValue,he]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [h, Pi.add_apply]
    congr 1
    push_cast; ring

theorem contDiff_cutoff (L : ℝ) {k : ℕ} [NeZero k] (B : Finset (Fin 3 → ZMod k)) :
    ContDiff ℝ 1 (cutoff L B) := by
  exact (contDiff_interp _).comp (f := fun x : Space => fun i => x i * k / L) (by fun_prop)

theorem cutoff_eq_one (L : ℝ) {k : ℕ} [NeZero k] (B : Finset (Fin 3 → ZMod k)) {x : Space}
    (hx : boxOf L k x ∈ B) : cutoff L B x = 1 := by
  refine interp_eq_const fun m hm' => ?_
  unfold cornerValue
  refine ite_eq_left ?_
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, boxOf L k x, hx, fun i => ?_⟩
  exact natAbs_valMinAbs_int_le k (hm' i)

theorem cutoff_eq_zero (L : ℝ) {k : ℕ} [NeZero k] (B : Finset (Fin 3 → ZMod k)) {x : Space}
    (hx : boxOf L k x ∉ boxNear 2 B) : cutoff L B x = 0 := by
  refine interp_eq_const fun m hm' => ?_
  unfold cornerValue
  refine ite_eq_right fun hm => hx ?_
  obtain ⟨-, c, hc, h⟩ := Finset.mem_filter.1 hm
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hc, fun i => ?_⟩
  have key : (boxOf L k x i - corner k m i).valMinAbs.natAbs ≤ 1 := by
    rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
    exact natAbs_valMinAbs_int_le k (hm' i)
  have := (natAbs_valMinAbs_triangle _ (corner k m i) (c i)).trans (Nat.add_le_add key (h i))
  exact this

theorem norm_fderiv_cutoff_le {K : NNReal} (hK : LipschitzWith K bump) {L : ℝ} (hL : 0 < L) {k : ℕ}
    [NeZero k] (B : Finset (Fin 3 → ZMod k)) (x : Space) :
    ‖fderiv ℝ (cutoff L B) x‖ ≤ (648 * K + 1) * k / L := by
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  have hc : Continuous fun x' : Space => fun i => x' i * k / L := by fun_prop
  filter_upwards [hc.continuousAt.eventually (eventually_window _)] with x' hx'
  have hi : ∀ i, |x' i * k / L - x i * k / L| ≤ k / L * ‖x' - x‖ := by
    intro i
    have h1 : x' i * k / L - x i * k / L = k / L * (x' - x) i := by
      simp only [PiLp.sub_apply]; ring
    rw [h1, abs_mul, abs_of_nonneg (by positivity)]
    gcongr
    exact PiLp.norm_apply_le (x' - x) i
  rw [Real.norm_eq_abs]
  refine (interp_sub_le hK (cornerValue_nonneg B) (cornerValue_le_one B) hx' hi).trans ?_
  calc _ ≤ (648 * K + 1) * (k / L * ‖x' - x‖) := by gcongr; linarith
    _ = _ := by ring

theorem exists_box_cutoff_aux : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (k : ℕ) [NeZero k]
    (B : Finset (Fin 3 → ZMod k)), 0 < L → ∃ θ : Space → ℝ, ContDiff ℝ 1 θ ∧
      (∀ x (u : Fin 3 → ℤ), θ (x + period L u) = θ x) ∧ (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
      (∀ x, boxOf L k x ∈ B → θ x = 1) ∧ (∀ x, boxOf L k x ∉ boxNear 2 B → θ x = 0) ∧
      ∀ x, ‖fderiv ℝ θ x‖ ≤ C * k / L := by
  obtain ⟨K, hK⟩ := exists_lipschitz_bump
  refine ⟨648 * K + 1, by positivity, fun L k _ B hL => ⟨cutoff L B, contDiff_cutoff L B,
    cutoff_period hL B, fun x => ⟨interp_nonneg (cornerValue_nonneg B) _,
      interp_le_one (cornerValue_le_one B) _⟩, fun x => cutoff_eq_one L B,
    fun x => cutoff_eq_zero L B, norm_fderiv_cutoff_le hK hL B⟩⟩

end Bulk.IdealRegion
