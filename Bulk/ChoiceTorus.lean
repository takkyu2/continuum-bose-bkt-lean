-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.ChoiceDefs
public import Bulk.FieldBoundBoxes
import Bulk.Theta
public import Bulk.LoopBoundsHeat

/-!
# Cells and small disks on the torus
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk.Choice

open Bulk.Cubic

/-! ### The distance on the torus -/

@[fun_prop]
theorem measurable_torusNorm (L : ℝ) : Measurable (torusNorm L) := by
  unfold torusNorm
  exact Measurable.iInf fun u => by fun_prop

theorem torusNorm_add_period (L : ℝ) (z : Space) (u : Fin 3 → ℤ) :
    torusNorm L (z + period L u) = torusNorm L z := by
  unfold torusNorm
  rw [← (Equiv.addLeft u).iInf_comp (g := fun u' => ‖z + period L u'‖)]
  refine iInf_congr fun u' => ?_
  rw [Equiv.coe_addLeft, LoopBounds.period_add, add_assoc]

theorem torusNorm_neg (L : ℝ) (z : Space) : torusNorm L (-z) = torusNorm L z := by
  unfold torusNorm
  rw [← (Equiv.neg (Fin 3 → ℤ)).iInf_comp]
  refine iInf_congr fun u => ?_
  rw [Equiv.neg_apply, LoopBounds.period_neg, ← neg_add, norm_neg]

theorem torusNorm_sub_comm (L : ℝ) (x y : Space) : torusNorm L (x - y) = torusNorm L (y - x) := by
  rw [← torusNorm_neg, neg_sub]

theorem torusNorm_sub_period (L : ℝ) (x y : Space) (u u' : Fin 3 → ℤ) :
    torusNorm L (x + period L u - (y + period L u')) = torusNorm L (x - y) := by
  rw [show x + period L u - (y + period L u') = x - y + period L (u - u') by
    rw [sub_eq_add_neg u, LoopBounds.period_add, LoopBounds.period_neg]; abel, torusNorm_add_period]

theorem torusNorm_le (L : ℝ) (z : Space) (u : Fin 3 → ℤ) : torusNorm L z ≤ ‖z + period L u‖ :=
  ciInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩ u

theorem exists_norm_lt {L r : ℝ} {z : Space} (h : torusNorm L z < r) :
    ∃ u : Fin 3 → ℤ, ‖z + period L u‖ < r := exists_lt_of_ciInf_lt h

theorem torusNorm_triangle (L : ℝ) (x y : Space) :
    torusNorm L (x + y) ≤ torusNorm L x + ‖y‖ := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨u, hu⟩ := exists_norm_lt (lt_add_of_pos_right (torusNorm L x) hε)
  calc torusNorm L (x + y) ≤ ‖x + y + period L u‖ := torusNorm_le _ _ _
    _ = ‖(x + period L u) + y‖ := by congr 1; abel
    _ ≤ ‖x + period L u‖ + ‖y‖ := norm_add_le _ _
    _ < _ := by linarith

/-! ### Small disks -/

theorem volume_ball_le (x : Space) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) ≤ ENNReal.ofReal (8 * r ^ 3) := by
  rcases hr.eq_or_lt with hr | hr
  · subst r; simp
  rw [show 8 * r ^ 3 = (2 * r) ^ 3 by ring,
    ← FieldBound.volume_square (by positivity) (fun i => x i - r)]
  refine measure_mono fun z hz i => ?_
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hj := (PiLp.norm_apply_le (z - x) i).trans_lt hz
  rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hj
  exact ⟨by linarith, by linarith⟩

/-- In a translate of the cell, the points close to a given point have a small volume. -/
theorem volume_near_le {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (x₀ y : Space) :
    volume {x | x - x₀ ∈ cell L ∧ torusNorm L (x - y) ≤ r} ≤ ENNReal.ofReal (64 * r ^ 3) := by
  classical
  set B := Metric.ball (y - x₀) (2 * r) with hB
  have hm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hf : Measurable (B.indicator (1 : Space → ℝ≥0∞)) := measurable_one.indicator hm
  have hN : MeasurableSet {x : Space | x - x₀ ∈ cell L ∧ torusNorm L (x - y) ≤ r} :=
    ((LoopBounds.measurableSet_cell L).preimage (by fun_prop)).inter
      (measurableSet_le ((measurable_torusNorm L).comp (by fun_prop)) measurable_const)
  calc volume {x | x - x₀ ∈ cell L ∧ torusNorm L (x - y) ≤ r}
      = ∫⁻ x, {x | x - x₀ ∈ cell L ∧ torusNorm L (x - y) ≤ r}.indicator 1 x :=
        (lintegral_indicator_one hN).symm
    _ = ∫⁻ x, {x | x - x₀ ∈ cell L ∧ torusNorm L (x - y) ≤ r}.indicator 1 (x + x₀) :=
        (lintegral_add_right_eq_self _ x₀).symm
    _ ≤ ∫⁻ x, (cell L).indicator (fun x => ∑' u : Fin 3 → ℤ, B.indicator 1 (x + period L u)) x := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x + x₀ ∈ {x | x - x₀ ∈ cell L ∧ torusNorm L (x - y) ≤ r}
        · have h1 : x ∈ cell L := by simpa using hx.1
          obtain ⟨u, hu⟩ := exists_norm_lt (hx.2.trans_lt (by linarith : r < 2 * r))
          rw [indicator_of_mem hx, indicator_of_mem h1]
          refine le_trans (le_of_eq ?_) (ENNReal.le_tsum u)
          rw [indicator_of_mem]
          · rfl
          · rw [hB, Metric.mem_ball, dist_eq_norm]
            convert hu using 2
            abel
        · rw [indicator_of_notMem hx]; exact zero_le
    _ = ∫⁻ x, B.indicator 1 x := by
        rw [lintegral_indicator (LoopBounds.measurableSet_cell L), LoopBounds.lintegral_eq_tsum_cell hL]
        exact lintegral_tsum fun u => (hf.comp (measurable_id.add_const (period L u))).aemeasurable
    _ = volume B := lintegral_indicator_one hm
    _ ≤ _ := (volume_ball_le _ (by positivity)).trans (le_of_eq (by ring_nf))

/-! ### Cells -/

/-- The corner of a cell. -/
def corner (s : ℝ) (q : Fin 3 → ℤ) : Space := WithLp.toLp 2 fun l => s * q l

theorem corner_apply (s : ℝ) (q : Fin 3 → ℤ) (l : Fin 3) : corner s q l = s * q l := rfl

/-- The points of a cell of side `s` with a distance at least `r₀` to the boundary. -/
def core (s r₀ : ℝ) : Set Space := {x | ∀ l, r₀ ≤ x l ∧ x l ≤ s - r₀}

theorem mem_planeBox_iff {s : ℝ} {q : Fin 3 → ℤ} {x : Space} :
    x ∈ planeBox s q ↔ x - corner s q ∈ cell s := by
  simp only [planeBox, cell, mem_setOf_eq, mem_Ico, PiLp.sub_apply, corner_apply]
  refine forall_congr' fun l => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem core_subset_cell {s r₀ : ℝ} (hr : 0 < r₀) : core s r₀ ⊆ cell s := fun x hx l => by
  have := hx l
  exact ⟨by linarith, by linarith⟩

theorem cell_mono {s L : ℝ} (h : s ≤ L) : cell s ⊆ cell L := fun x hx l =>
  ⟨(hx l).1, (hx l).2.trans_le h⟩

theorem measurableSet_core (s r₀ : ℝ) : MeasurableSet (core s r₀) := by
  have : core s r₀ = ⋂ l : Fin 3, (fun x : Space => x l) ⁻¹' Icc r₀ (s - r₀) := by ext; simp [core]
  rw [this]
  exact .iInter fun i => measurableSet_Icc.preimage (by fun_prop)

theorem measurableSet_planeBox (s : ℝ) (q : Fin 3 → ℤ) : MeasurableSet (planeBox s q) := by
  have : planeBox s q = (fun x => x - corner s q) ⁻¹' cell s := by ext; simp [mem_planeBox_iff]
  rw [this]
  exact (LoopBounds.measurableSet_cell s).preimage (by fun_prop)

theorem volume_core {s r₀ : ℝ} (hs : 2 * r₀ ≤ s) :
    volume (core s r₀) = ENNReal.ofReal ((s - 2 * r₀) ^ 3) := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage
    (s := Set.univ.pi fun _ : Fin 3 => Icc r₀ (s - r₀))
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet
  have h2 : core s r₀ = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin 3 => Icc r₀ (s - r₀)) := by
    ext x; simp only [core, mem_setOf_eq, mem_preimage, mem_univ_pi, mem_Icc]; rfl
  rw [h2, h, volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by linarith)]
  congr 2
  ring

/-- The strip at the boundary of a cell is small. -/
theorem volume_strip_le {s r₀ : ℝ} (hr : 0 < r₀) (hs : 2 * r₀ ≤ s) :
    volume (cell s \ core s r₀) ≤ ENNReal.ofReal (6 * r₀ * s ^ 2) := by
  have hs0 : 0 < s := by linarith
  rw [measure_sdiff (core_subset_cell hr) (measurableSet_core s r₀).nullMeasurableSet
    (by rw [volume_core hs]; exact ENNReal.ofReal_ne_top), volume_core hs,
    LoopBounds.volume_cell hs0, ← ENNReal.ofReal_sub _ (pow_nonneg (sub_nonneg.mpr hs) 3)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [mul_nonneg (sq_nonneg r₀) (sub_nonneg.mpr hs), pow_nonneg hr.le 3]

theorem norm_le_of_mem_cell {s : ℝ} (hs : 0 < s) {x : Space} (hx : x ∈ cell s) : ‖x‖ ≤ 2 * s := by
  have h := LoopBounds.norm_sq_le_of_mem_cell hx
  nlinarith [norm_nonneg x, sq_nonneg s]

/-- Points of the cores of different cells are far from each other. -/
theorem lt_torusNorm_of_boxClass_ne {N : ℕ} {s r₀ : ℝ} (hs : 0 < s) (hr : 0 < r₀)
    {q q' : Fin 3 → ℤ} {x x' : Space} (hq : (fun l => (q l : ZMod N)) ≠ fun l => (q' l : ZMod N))
    (hx : x - corner s q ∈ core s r₀) (hx' : x' - corner s q' ∈ core s r₀) :
    r₀ < torusNorm (N * s) (x - x') := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hq
  refine lt_of_lt_of_le (by linarith : r₀ < 2 * r₀) (le_ciInf fun u => ?_)
  have h1 := hx l
  have h2 := hx' l
  simp only [PiLp.sub_apply, corner_apply] at h1 h2
  have hne : q l - q' l + N * u l ≠ 0 := fun h => hl <| by
    have h3 : q' l = q l + N * u l := by omega
    simp [h3]
  have h3 : 2 * r₀ ≤ |(x - x' + period (N * s) u) l| := by
    have e : (x - x' + period (N * s) u) l = s * (q l - q' l + N * u l : ℤ) +
        ((x l - s * q l) - (x' l - s * q' l)) := by
      simp only [PiLp.add_apply, PiLp.sub_apply, period]
      push_cast; ring
    rw [e, le_abs]
    rcases lt_or_gt_of_ne hne with h | h
    · right
      have : ((q l - q' l + N * u l : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      nlinarith
    · left
      have : (1 : ℝ) ≤ ((q l - q' l + N * u l : ℤ) : ℝ) := by exact_mod_cast h
      nlinarith
  exact h3.trans (by simpa using PiLp.norm_apply_le (x - x' + period (N * s) u) l)

end Bulk.Choice
