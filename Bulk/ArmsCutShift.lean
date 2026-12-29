-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.CutKernel
public import Bulk.UnfoldGrid

/-!
# Translations of all particles

The kernels on the time grid do not change when all particles are shifted by the same vector. The
integral over the cell of a periodic function does not change when the cell is translated.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk.ArmsCut

open Unfold Cut

variable {n : ℕ}

/-! ### The kernels -/

theorem freeKernel_translate (h : ℝ) (X Y : Fin n → Space) (a : Space) :
    freeKernel h (fun i => X i + a) (fun i => Y i + a) = freeKernel h X Y := by
  unfold freeKernel
  simp_rw [add_sub_add_right_eq_sub]

theorem energy_translate (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (X : Fin n → Space) (a : Space) :
    energy v L m (fun i => X i + a) = energy v L m X := by
  unfold energy
  simp_rw [add_sub_add_right_eq_sub]

theorem gridKernel_translate {v : Space → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {h : ℝ} (hh : 0 < h) (m : ℕ)
    (a : Space) : ∀ (j : ℕ) (X Y : Fin n → Space),
      ENNReal.ofReal (gridKernel (energy v L m) h j (fun i => X i + a) fun i => Y i + a) =
        ENNReal.ofReal (gridKernel (energy v L m) h j X Y)
  | 0, X, Y => by rw [gridKernel, gridKernel, freeKernel_translate, energy_translate]
  | j + 1, X, Y => by
    have hU := measurable_energy (ι := Fin n) hv L m
    have hm := measurable_ofReal_gridKernel hU h
    have h1 : Measurable fun Q => ENNReal.ofReal
        (gridKernel (energy v L m) h 0 (fun i => X i + a) Q) *
          ENNReal.ofReal (gridKernel (energy v L m) h j Q fun i => Y i + a) :=
      (IsInvariantKernel.measurable_right (hm 0) _).mul (IsInvariantKernel.measurable_left (hm j) _)
    rw [ofReal_gridKernel_succ' hU (energy_nonneg v L m) hh,
      ofReal_gridKernel_succ' hU (energy_nonneg v L m) hh,
      ← (measurePreserving_add_right (volume : Measure (Fin n → Space))
        fun _ => a).lintegral_comp h1]
    refine lintegral_congr fun Q => ?_
    exact congrArg₂ (· * ·) (gridKernel_translate hv L hh m a 0 X Q)
      (gridKernel_translate hv L hh m a j Q Y)

/-! ### The symmetrized kernel with a free pair of end points -/

/-- The kernel from `x, Y` to `x', Y`, summed over all moves of the end point. -/
def openKernel (v : Space → ℝ≥0∞) (L h : ℝ) (m j : ℕ) (x x' : Space) (Y : Fin n → Space) : ℝ≥0∞ :=
  ∑' g : Move (n + 1), ENNReal.ofReal (gridKernel (energy v L m) h j
    (Fin.cons x Y : Fin (n + 1) → Space) (move L g (Fin.cons x' Y : Fin (n + 1) → Space)))

theorem cons_translate (x a : Space) (Y : Fin n → Space) :
    (Fin.cons (x + a) fun i => Y i + a : Fin (n + 1) → Space) =
      fun i => (Fin.cons x Y : Fin (n + 1) → Space) i + a := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem cons_period (L : ℝ) (x : Space) (Y : Fin n → Space) (u : Fin n → Fin 3 → ℤ) :
    (Fin.cons x fun i => Y i + period L (u i) : Fin (n + 1) → Space) =
      move L ⟨1, Fin.cons 0 u⟩ (Fin.cons x Y : Fin (n + 1) → Space) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [move, period_zero]

theorem openKernel_translate {v : Space → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {h : ℝ} (hh : 0 < h)
    (m j : ℕ) (x x' a : Space) (Y : Fin n → Space) :
    openKernel v L h m j (x + a) (x' + a) (fun i => Y i + a) = openKernel v L h m j x x' Y := by
  refine tsum_congr fun g => ?_
  rw [cons_translate, cons_translate, ← gridKernel_translate hv L hh m a j
    (Fin.cons x Y : Fin (n + 1) → Space)]
  congr 2
  funext i
  simp only [move]
  exact add_right_comm _ _ _

theorem openKernel_period {v : Space → ℝ≥0∞} (hv : Measurable v) {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    (m j : ℕ) (x x' : Space) (Y : Fin n → Space) (u : Fin n → Fin 3 → ℤ) :
    openKernel v L h m j x x' (fun i => Y i + period L (u i)) = openKernel v L h m j x x' Y := by
  have hF := isFold_move hL (n + 1)
  have hK := isInvariant_gridKernel hv L hh m j (n + 1)
  unfold openKernel
  rw [cons_period, cons_period]
  exact (hF.tsum_act (fun Z => ENNReal.ofReal (gridKernel (energy v L m) h j _ Z)) _ _).trans
    (hF.tsum_left' hK _ _ _)

theorem measurable_openKernel {v : Space → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m j : ℕ)
    (x x' : Space) : Measurable fun Y : Fin n → Space => openKernel v L h m j x x' Y := by
  have hcons : ∀ z : Space, Measurable fun Y : Fin n → Space => (Fin.cons z Y : Fin (n + 1) → Space) :=
    fun z => measurable_cons measurable_const measurable_id
  exact Measurable.tsum fun g =>
    (measurable_ofReal_gridKernel (measurable_energy hv L m) h j).comp
      ((hcons x).prodMk ((measurable_move L g).comp (hcons x')))

/-! ### Periodic functions on the cell -/

/-- Exactly one shift of a configuration lies in the cell. -/
theorem tsum_indicator_cell {L : ℝ} (hL : 0 < L) (X : Fin n → Space) :
    ∑' u : Fin n → Fin 3 → ℤ, {X : Fin n → Space | ∀ i, X i ∈ cell L}.indicator
      (fun _ => (1 : ℝ≥0∞)) (fun i => X i + period L (u i)) = 1 := by
  have hiff : ∀ u : Fin n → Fin 3 → ℤ, (fun i => X i + period L (u i)) ∈
      {X : Fin n → Space | ∀ i, X i ∈ cell L} ↔ u = fun i => -fun k => ⌊X i k / L⌋ := by
    intro u
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    have h := sub_period_mem_cell_iff hL (X i) (-u i)
    rw [Unfold.period_neg, sub_neg_eq_add] at h
    exact h.trans (eq_comm.trans neg_eq_iff_eq_neg)
  rw [tsum_eq_single (fun i => -fun k => ⌊X i k / L⌋) fun u hu =>
    indicator_of_notMem (fun h => hu ((hiff u).1 h)) _]
  exact indicator_of_mem ((hiff _).2 rfl) _

/-- **The integral over the cell of a periodic function does not change under translations.** -/
theorem setLIntegral_cell_translate {L : ℝ} (hL : 0 < L) {G : (Fin n → Space) → ℝ≥0∞}
    (hG : Measurable G) (hp : ∀ Y (u : Fin n → Fin 3 → ℤ), G (fun i => Y i + period L (u i)) = G Y)
    (a : Space) :
    ∫⁻ Y in {Y : Fin n → Space | ∀ i, Y i ∈ cell L}, G (fun i => Y i + a) =
      ∫⁻ Y in {Y : Fin n → Space | ∀ i, Y i ∈ cell L}, G Y := by
  set C : Set (Fin n → Space) := {Y | ∀ i, Y i ∈ cell L} with hC
  have hCm : MeasurableSet C := by
    simp only [hC, ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurableSet_cell L).preimage (measurable_pi_apply i)
  have hone : Measurable (C.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hCm
  have h1 : ∫⁻ Y in C, G (fun i => Y i + a) =
      ∫⁻ Y, C.indicator (fun _ => (1 : ℝ≥0∞)) (fun i => Y i - a) * G Y := by
    rw [← lintegral_indicator hCm,
      ← lintegral_add_right_eq_self (μ := (volume : Measure (Fin n → Space)))
        (fun Y => C.indicator (fun _ => (1 : ℝ≥0∞)) (fun i => Y i - a) * G Y) fun _ => a]
    refine lintegral_congr fun Y => ?_
    have h2 : (fun i => Y i + a - a) = Y := funext fun i => add_sub_cancel_right _ _
    change C.indicator (fun Y => G fun i => Y i + a) Y =
      C.indicator (fun _ => (1 : ℝ≥0∞)) (fun i => Y i + a - a) * G fun i => Y i + a
    rw [h2]
    by_cases hY : Y ∈ C
    · rw [indicator_of_mem hY, indicator_of_mem hY, one_mul]
    · rw [indicator_of_notMem hY, indicator_of_notMem hY, zero_mul]
  have hmu : ∀ u : Fin n → Fin 3 → ℤ, Measurable fun Y : Fin n → Space =>
      C.indicator (fun _ => (1 : ℝ≥0∞)) (fun i => Y i - a + period L (u i)) := fun u =>
    hone.comp (by fun_prop)
  rw [h1, lintegral_space_eq hL]
  have h4 : ∀ (u : Fin n → Fin 3 → ℤ) (Y : Fin n → Space),
      C.indicator (fun _ => (1 : ℝ≥0∞)) (fun i => Y i + period L (u i) - a) *
        G (fun i => Y i + period L (u i)) =
      C.indicator (fun _ => (1 : ℝ≥0∞)) (fun i => Y i - a + period L (u i)) * G Y := by
    intro u Y
    rw [hp]
    congr 2
    funext i
    exact add_sub_right_comm _ _ _
  simp_rw [h4]
  rw [← lintegral_tsum fun u => (Unfold.measurable_mul (hmu u) hG).aemeasurable]
  refine lintegral_congr fun Y => ?_
  rw [ENNReal.tsum_mul_right, tsum_indicator_cell hL fun i => Y i - a, one_mul]

end Bulk.ArmsCut
