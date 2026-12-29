-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.FreePathsWalk

/-!
# The maximal displacement of a free walk

Lévy's maximal inequality and its consequence for the three-dimensional Gaussian walk.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk.FreePaths

open Sausage (walkLaw heatLaw walkPos shiftSteps spliceSteps)

variable {h : ℝ} [hh : Fact (0 < h)]

theorem indicator_one_le {α : Type*} {A : Set α} {c : ℝ≥0∞} {ω : α} (hc : ω ∈ A → 1 ≤ c) :
    A.indicator 1 ω ≤ c := by
  by_cases hω : ω ∈ A
  · rw [indicator_of_mem hω]; exact hc hω
  · rw [indicator_of_notMem hω]; exact zero_le

/-! ### The maximal displacement -/

/-- The largest distance from the start during the first `n` steps. -/
def maxDisp (n : ℕ) (ω : ℕ → Space) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => ‖walkPos ω k‖

theorem norm_walkPos_le_maxDisp {k n : ℕ} (hk : k ≤ n) (ω : ℕ → Space) :
    ‖walkPos ω k‖ ≤ maxDisp n ω :=
  Finset.le_sup' (fun k => ‖walkPos ω k‖) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

theorem maxDisp_le_iff {n : ℕ} {ω : ℕ → Space} {x : ℝ} :
    maxDisp n ω ≤ x ↔ ∀ k ≤ n, ‖walkPos ω k‖ ≤ x := by
  unfold maxDisp
  rw [Finset.sup'_le_iff]
  simp [Nat.lt_succ_iff]

theorem le_maxDisp_iff {n : ℕ} {ω : ℕ → Space} {x : ℝ} :
    x ≤ maxDisp n ω ↔ ∃ k ≤ n, x ≤ ‖walkPos ω k‖ := by
  unfold maxDisp
  rw [Finset.le_sup'_iff]
  simp [Nat.lt_succ_iff]

theorem maxDisp_nonneg (n : ℕ) (ω : ℕ → Space) : 0 ≤ maxDisp n ω :=
  (norm_nonneg _).trans (norm_walkPos_le_maxDisp (Nat.zero_le n) ω)

theorem maxDisp_mono {m n : ℕ} (hmn : m ≤ n) (ω : ℕ → Space) : maxDisp m ω ≤ maxDisp n ω :=
  maxDisp_le_iff.2 fun _ hk => norm_walkPos_le_maxDisp (hk.trans hmn) ω

theorem walkPos_congr {k : ℕ} {ω ω' : ℕ → Space} (hω : ∀ i < k, ω i = ω' i) :
    walkPos ω k = walkPos ω' k :=
  Finset.sum_congr rfl fun i hi => hω i (Finset.mem_range.1 hi)

theorem maxDisp_congr {n : ℕ} {ω ω' : ℕ → Space} (hω : ∀ i < n, ω i = ω' i) :
    maxDisp n ω = maxDisp n ω' := by
  refine le_antisymm (maxDisp_le_iff.2 fun k hk => ?_) (maxDisp_le_iff.2 fun k hk => ?_)
  · rw [walkPos_congr fun i hi => hω i (hi.trans_le hk)]
    exact norm_walkPos_le_maxDisp hk ω'
  · rw [← walkPos_congr fun i hi => hω i (hi.trans_le hk)]
    exact norm_walkPos_le_maxDisp hk ω

@[fun_prop]
theorem measurable_maxDisp (n : ℕ) : Measurable (maxDisp n) := by
  have h1 : maxDisp n = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun k ω => ‖walkPos ω k‖ := by
    funext ω
    simp [maxDisp, Finset.sup'_apply]
  rw [h1]
  exact Finset.measurable_sup' _ fun k _ => (measurable_walkPos k).norm

/-- The displacement up to a later time is at most the sum of the displacements of the two parts. -/
theorem maxDisp_add_le (m n : ℕ) (ω : ℕ → Space) :
    maxDisp (m + n) ω ≤ maxDisp m ω + maxDisp n (shiftSteps m ω) := by
  refine maxDisp_le_iff.2 fun k hk => ?_
  rcases le_or_gt k m with hkm | hkm
  · exact (norm_walkPos_le_maxDisp hkm ω).trans
      (le_add_of_nonneg_right (maxDisp_nonneg _ _))
  · obtain ⟨i, rfl⟩ : ∃ i, k = m + i := ⟨k - m, by omega⟩
    rw [Sausage.walkPos_add]
    exact (norm_add_le _ _).trans (add_le_add (norm_walkPos_le_maxDisp le_rfl ω)
      (norm_walkPos_le_maxDisp (by omega) _))

/-! ### The law of one position -/

theorem lintegral_comp_walkPos (n : ℕ) {g : Space → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (walkPos ω (n + 1)) ∂freeWalk h =
      ∫⁻ v, ENNReal.ofReal (heat ((n + 1 : ℕ) * h) v) * g v := by
  have h1 := lintegral_map (μ := walkLaw (heatLaw h)) hg (measurable_walkPos (n + 1))
  unfold freeWalk
  rw [← h1, Sausage.map_walkPos_heat (heatLaw h) rfl hh.out n, lintegral_heatLaw hg]

/-- The law of a position is symmetric. -/
theorem lintegral_comp_neg_walkPos (n : ℕ) {g : Space → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (-walkPos ω n) ∂freeWalk h = ∫⁻ ω, g (walkPos ω n) ∂freeWalk h := by
  cases n with
  | zero => simp [walkPos]
  | succ n =>
    rw [lintegral_comp_walkPos n hg, lintegral_comp_walkPos n (g := fun v => g (-v)) (by fun_prop),
      ← lintegral_neg_eq_self]
    simp [Unfold.heat_neg]

theorem lintegral_exp_walkPos_le {n : ℕ} {t : ℝ} (ht : 0 < t) (hn : n * h ≤ t) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (‖walkPos ω n‖ ^ 2 / (8 * t))) ∂freeWalk h ≤ 4 := by
  have hpos := hh.out
  cases n with
  | zero => simp [walkPos]
  | succ n =>
    have hs : 0 < ((n + 1 : ℕ) : ℝ) * h := by positivity
    rw [lintegral_comp_walkPos n (g := fun v => ENNReal.ofReal (Real.exp (‖v‖ ^ 2 / (8 * t))))
      (by fun_prop)]
    set s := ((n + 1 : ℕ) : ℝ) * h
    calc ∫⁻ v, ENNReal.ofReal (heat s v) * ENNReal.ofReal (Real.exp (‖v‖ ^ 2 / (8 * t)))
        ≤ ∫⁻ v, 4 * ENNReal.ofReal (heat (2 * s) v) := by
          refine lintegral_mono fun v => ?_
          have h0 : 4 * ENNReal.ofReal (heat (2 * s) v) = ENNReal.ofReal (4 * heat (2 * s) v) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          rw [← ENNReal.ofReal_mul (Unfold.heat_nonneg hs v), h0]
          refine ENNReal.ofReal_le_ofReal ?_
          refine le_trans ?_ (heat_wider hs v)
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Unfold.heat_nonneg hs v)
          gcongr
      _ = 4 := by
          rw [lintegral_const_mul _ (by fun_prop), Unfold.lintegral_heat (by positivity), mul_one]

/-! ### Lévy's inequality -/

open Classical in
/-- The indicator of `x ≤ y` with values in `[0,∞]`. -/
def oneLe (x y : ℝ) : ℝ≥0∞ := if x ≤ y then 1 else 0

theorem measurable_oneLe (x : ℝ) : Measurable (oneLe x) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem oneLe_le_one (x y : ℝ) : oneLe x y ≤ 1 := by unfold oneLe; split_ifs <;> simp

theorem oneLe_of_le {x y : ℝ} (hxy : x ≤ y) : oneLe x y = 1 := by unfold oneLe; simp [hxy]

/-- From a point outside of the ball the walk is outside again with probability at least `1/2`. -/
theorem one_le_two_mul_oneLe {x : ℝ} {y : Space} (hy : x ≤ ‖y‖) (n : ℕ) :
    1 ≤ 2 * ∫⁻ ω, oneLe x ‖y + walkPos ω n‖ ∂freeWalk h := by
  have hm : Measurable fun v : Space => oneLe x ‖y + v‖ :=
    (measurable_oneLe x).comp (by fun_prop)
  have hw := measurable_walkPos n
  have h1 := lintegral_comp_neg_walkPos (h := h) n hm
  calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂freeWalk h := by simp
    _ ≤ ∫⁻ ω, (oneLe x ‖y + walkPos ω n‖ + oneLe x ‖y + -walkPos ω n‖) ∂freeWalk h := by
        refine lintegral_mono fun ω => ?_
        by_cases h2 : x ≤ ‖y + walkPos ω n‖
        · simp [oneLe_of_le h2]
        · have h3 : x ≤ ‖y + -walkPos ω n‖ := by
            push Not at h2
            have h4 := norm_add_le (y + walkPos ω n) (y + -walkPos ω n)
            have h5 : y + walkPos ω n + (y + -walkPos ω n) = (2 : ℝ) • y := by
              rw [two_smul]; abel
            rw [h5, norm_smul, Real.norm_of_nonneg (by norm_num)] at h4
            linarith
          simp [oneLe_of_le h3]
    _ = _ := by rw [lintegral_add_left (f := fun ω => oneLe x ‖y + walkPos ω n‖) (hm.comp hw), h1, two_mul]

/-- **Lévy's inequality** for the walk from any point `y`. -/
theorem levy (x : ℝ) : ∀ (n : ℕ) (y : Space),
    ∫⁻ ω, (⨆ k ∈ Finset.range (n + 1), oneLe x ‖y + walkPos ω k‖) ∂freeWalk h ≤
      2 * ∫⁻ ω, oneLe x ‖y + walkPos ω n‖ ∂freeWalk h := by
  have hm : ∀ (n : ℕ) (y : Space), Measurable fun ω : ℕ → Space =>
      (⨆ k ∈ Finset.range (n + 1), oneLe x ‖y + walkPos ω k‖) := fun n y =>
    Measurable.iSup fun k => Measurable.iSup fun _ => (measurable_oneLe x).comp
      ((measurable_const.add (measurable_walkPos k)).norm)
  intro n
  induction n with
  | zero =>
    intro y
    have h1 : ∀ ω : ℕ → Space, (⨆ k ∈ Finset.range (0 + 1), oneLe x ‖y + walkPos ω k‖) =
        oneLe x ‖y + walkPos ω 0‖ := by intro ω; simp
    simp_rw [h1]
    exact le_mul_of_one_le_left' (by norm_num)
  | succ n ih =>
    intro y
    by_cases hy : x ≤ ‖y‖
    · refine le_trans ?_ (one_le_two_mul_oneLe hy (n + 1))
      calc _ ≤ ∫⁻ _, 1 ∂freeWalk h :=
            lintegral_mono fun ω => iSup₂_le fun k _ => oneLe_le_one _ _
        _ = 1 := by simp
    · have hR : Measurable fun ω : ℕ → Space => oneLe x ‖y + walkPos ω (n + 1)‖ :=
        (measurable_oneLe x).comp ((measurable_const.add (measurable_walkPos _)).norm)
      rw [lintegral_consSteps (hm (n + 1) y), lintegral_consSteps hR, ← lintegral_const_mul']
      · refine lintegral_mono fun u => ?_
        rw [mul_left_comm]
        gcongr
        refine le_trans (lintegral_mono fun ω => ?_) ((ih (y + u)).trans (le_of_eq ?_))
        · refine iSup₂_le fun k hk => ?_
          cases k with
          | zero => simp [walkPos, oneLe, hy]
          | succ k =>
            rw [walkPos_consSteps, ← add_assoc]
            refine le_iSup₂ (f := fun k (_ : k ∈ Finset.range (n + 1)) =>
              oneLe x ‖y + u + walkPos ω k‖) k ?_
            rw [Finset.mem_range] at hk ⊢
            omega
        · simp_rw [walkPos_consSteps, ← add_assoc]
      · norm_num

/-- The Gaussian tail of the maximal displacement. -/
theorem freeWalk_le_maxDisp {n : ℕ} {t x : ℝ} (ht : 0 < t) (hn : n * h ≤ t) (hx : 0 ≤ x) :
    freeWalk h {ω | x ≤ maxDisp n ω} ≤ ENNReal.ofReal (8 * Real.exp (-(x ^ 2 / (8 * t)))) := by
  have hm : MeasurableSet {ω : ℕ → Space | x ≤ maxDisp n ω} :=
    measurableSet_le measurable_const (measurable_maxDisp n)
  have hw := measurable_walkPos n
  calc freeWalk h {ω | x ≤ maxDisp n ω}
      = ∫⁻ ω, {ω | x ≤ maxDisp n ω}.indicator 1 ω ∂freeWalk h := (lintegral_indicator_one hm).symm
    _ ≤ ∫⁻ ω, (⨆ k ∈ Finset.range (n + 1), oneLe x ‖(0 : Space) + walkPos ω k‖) ∂freeWalk h := by
        refine lintegral_mono fun ω => indicator_one_le fun hω => ?_
        obtain ⟨k, hk, hxk⟩ := le_maxDisp_iff.1 hω
        refine le_trans ?_ (le_iSup₂ (f := fun k (_ : k ∈ Finset.range (n + 1)) =>
          oneLe x ‖(0 : Space) + walkPos ω k‖) k (Finset.mem_range.2 (by omega)))
        rw [zero_add, oneLe_of_le hxk]
    _ ≤ 2 * ∫⁻ ω, oneLe x ‖(0 : Space) + walkPos ω n‖ ∂freeWalk h := levy x n 0
    _ ≤ 2 * ∫⁻ ω, ENNReal.ofReal (Real.exp (-(x ^ 2 / (8 * t)))) *
          ENNReal.ofReal (Real.exp (‖walkPos ω n‖ ^ 2 / (8 * t))) ∂freeWalk h := by
        gcongr with ω
        rw [zero_add]
        by_cases h1 : x ≤ ‖walkPos ω n‖
        · rw [oneLe_of_le h1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            ENNReal.one_le_ofReal, Real.one_le_exp_iff]
          have : x ^ 2 / (8 * t) ≤ ‖walkPos ω n‖ ^ 2 / (8 * t) := by gcongr
          linarith
        · simp [oneLe, h1]
    _ ≤ 2 * (ENNReal.ofReal (Real.exp (-(x ^ 2 / (8 * t)))) * 4) := by
        rw [lintegral_const_mul _ (by fun_prop)]
        gcongr
        exact lintegral_exp_walkPos_le ht hn
    _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring

end Bulk.FreePaths
