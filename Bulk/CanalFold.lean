-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-- Adapted from Bulk.UnfoldFold to retain an arbitrary fixed initial point.
module

public import Bulk.DockPhysical

/-! # Folding a free walk while retaining its initial point -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Canal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Estuary Classical
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_blocks)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s h d b x R A H c δ θ C ε α η : ℝ}
    {n m j k r l a p : ℕ} {O : Fin m → Space} {y z o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Unfold

def pinned (z : Space) (L : ℝ) (j : ℕ) : Measure (Leg j) :=
  Measure.pi fun k => if k = 0 then Measure.dirac z else volume.restrict (cell L)

instance pin_finite (z : Space) (L : ℝ) {b : ℕ} (i : Fin b) [NeZero b] :
    SigmaFinite (if i = 0 then Measure.dirac z else volume.restrict (cell L)) := by
  split <;> infer_instance

instance (z : Space) (L : ℝ) (j : ℕ) : SigmaFinite (pinned z L j) := by
  unfold pinned;infer_instance

theorem snoc_plane (z : Space) (j : ℕ) {f : (Fin (j + 1 + 1) → Space) → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ w, f w ∂startLegs z (j + 1) =
      ∫⁻ w, (∫⁻ x, f (Fin.snoc w x)) ∂startLegs z j := by
  unfold startLegs
  rw [lintegral_pi_snoc _ hf]
  simp [Fin.last_pos.ne']

theorem snoc_torus (z : Space) (L : ℝ) (j : ℕ) {f : (Fin (j + 1 + 1) → Space) → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ w, f w ∂pinned z L (j + 1) =
      ∫⁻ w, (∫⁻ x in cell L, f (Fin.snoc w x)) ∂pinned z L j := by
  unfold pinned
  rw [lintegral_pi_snoc _ hf]
  simp [Fin.last_pos.ne']

/-- Folding of one leg, against a function that is periodic in every position. -/
theorem pinned_fold (z : Space) {L h : ℝ} (hL : 0 < L) (hh : 0 < h) : ∀ (j : ℕ) {G : (Fin (j + 1) → Space) → ℝ≥0∞}
    (_ : Measurable G)
    (_ : ∀ (c : Fin (j + 1) → Fin 3 → ℤ) w, G (fun k => w k + period L (c k)) = G w),
    ∫⁻ w, (∏ k : Fin j, ENNReal.ofReal (Bulk.heat h (w k.succ - w k.castSucc))) * G w ∂startLegs z j =
      ∫⁻ w, (∏ k : Fin j, ENNReal.ofReal (periodicHeat L h (w k.succ - w k.castSucc))) * G w
        ∂pinned z L j
  | 0, G, _, _ => by
    have h0 : startLegs z 0 = pinned z L 0 := by
      unfold startLegs pinned
      congr 1
      funext k
      simp [Fin.fin_one_eq_zero k]
    rw [h0]
    simp
  | j + 1, G, hG, hp => by
    have hq := measurable_ofReal_periodicHeat hL hh
    rw [snoc_plane _ _ (measurable_mul (measurable_steps (by fun_prop) _) hG),
      snoc_torus _ _ _ (measurable_mul (measurable_steps hq _) hG)]
    have hGs : Measurable fun p : (Fin (j + 1) → Space) × Space =>
        G (Fin.snoc p.1 p.2 : Fin (j + 1 + 1) → Space) :=
      hG.comp (measurable_snoc measurable_snd measurable_fst)
    -- the function of the first positions after the last one is folded
    set G' : (Fin (j + 1) → Space) → ℝ≥0∞ := fun w => ∫⁻ x in cell L,
      ENNReal.ofReal (periodicHeat L h (x - w (Fin.last j))) *
        G (Fin.snoc w x : Fin (j + 1 + 1) → Space) with hG'
    have hG'm : Measurable G' := by
      refine Measurable.lintegral_prod_right' (f := fun p : (Fin (j + 1) → Space) × Space =>
        ENNReal.ofReal (periodicHeat L h (p.2 - p.1 (Fin.last j))) *
          G (Fin.snoc p.1 p.2 : Fin (j + 1 + 1) → Space)) ?_
      exact (hq.comp (by fun_prop)).mul hGs
    have hsn : ∀ (w : Fin (j + 1) → Space) (x : Space) (c : Fin (j + 1) → Fin 3 → ℤ)
        (c' : Fin 3 → ℤ), G (Fin.snoc (fun k => w k + period L (c k)) (x + period L c') :
          Fin (j + 1 + 1) → Space) = G (Fin.snoc w x : Fin (j + 1 + 1) → Space) := by
      intro w x c c'
      rw [← hp (Fin.snoc c c' : Fin (j + 1 + 1) → Fin 3 → ℤ) (Fin.snoc w x)]
      congr 1
      funext k
      refine Fin.lastCases ?_ (fun k => ?_) k <;> simp
    have hG'p : ∀ (c : Fin (j + 1) → Fin 3 → ℤ) w, G' (fun k => w k + period L (c k)) = G' w := by
      intro c w
      refine lintegral_congr fun x => ?_
      have h1 := hsn w x c 0
      rw [period_zero, add_zero] at h1
      rw [h1, ← periodicHeat_add_period L h (x - w (Fin.last j)) (-c (Fin.last j)), period_neg]
      rw [sub_add_eq_sub_sub, sub_eq_add_neg (x - w (Fin.last j))]
    have hstep : ∀ w : Fin (j + 1) → Space,
        ∫⁻ x, ENNReal.ofReal (Bulk.heat h (x - w (Fin.last j))) *
          G (Fin.snoc w x : Fin (j + 1 + 1) → Space) = G' w := by
      intro w
      refine lintegral_heat_fold hL hh _ (hGs.comp (measurable_const.prodMk measurable_id)) ?_
      intro x u
      have h1 := hsn w x (fun _ => 0) u
      simpa [period_zero] using h1
    have hGw : ∀ w : Fin (j + 1) → Space,
        Measurable fun x => G (Fin.snoc w x : Fin (j + 1 + 1) → Space) := fun w =>
      hGs.comp (measurable_const.prodMk measurable_id)
    calc _ = ∫⁻ w, (∏ k : Fin j, ENNReal.ofReal (Bulk.heat h (w k.succ - w k.castSucc))) * G' w
          ∂startLegs z j := by
          refine lintegral_congr fun w => ?_
          simp_rw [prod_steps_snoc, mul_assoc]
          rw [lintegral_const_mul _ (measurable_mul (by fun_prop) (hGw w)), hstep]
      _ = _ := pinned_fold z hL hh j hG'm hG'p
      _ = _ := by
          refine lintegral_congr fun w => ?_
          simp_rw [prod_steps_snoc, mul_assoc]
          have h1 : Measurable fun x =>
              ENNReal.ofReal (periodicHeat L h (x - w (Fin.last j))) := hq.comp (by fun_prop)
          rw [lintegral_const_mul _ (measurable_mul h1 (hGw w))]

end Bulk.Canal
