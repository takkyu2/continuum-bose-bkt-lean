module

public import Bulk.CanalFold

/-! # Periodizing a bridge between two fixed points -/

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

def bridge (L h : ℝ) (y z : Space) (F : Leg j → ℝ≥0∞) :=
  ∫⁻ w, LoopBounds.arc L h h z w * F w ∂pinned y L j

def Invariant (L : ℝ) (F : Leg j → ℝ≥0∞) :=
  ∀ (w : Leg j) (u : Fin (j+1) → Fin 3 → ℤ), F (fun i => w i + period L (u i)) = F w

lemma lift (hL : 0 < L) (hh : 0 < h) {F : Leg j → ℝ≥0∞} (hf : Measurable F)
    (hp : Invariant L F) (y z : Space) :
    bridge L h y z F = ∑' u, armIntegral h y (z+period L u) F := by
  have hg : Measurable fun w : Leg j =>
      ENNReal.ofReal (periodicHeat L h (z-w (Fin.last j))) * F w :=
    ((measurable_ofReal_periodicHeat hL hh).comp (by fun_prop)).mul hf
  have he := pinned_fold y hL hh j hg (by
    intro a w
    rw [hp w a,show z - (w (Fin.last j)+period L (a (Fin.last j))) =
      z - w (Fin.last j)+period L (-a (Fin.last j)) by rw [LoopBounds.period_neg];abel,
      periodicHeat_add_period])
  unfold bridge armIntegral
  have hm (u : Fin 3 → ℤ) : Measurable (fun w : Leg j =>
      legKernel (Bulk.heat h) w (fun _ => z+period L u) * F w) :=
    Measurable.mul (by fun_prop) hf
  rw [← lintegral_tsum (fun u => (hm u).aemeasurable)]
  refine Eq.trans ?_ (he.symm.trans ?_)
  · refine lintegral_congr fun w => ?_
    have ht := blockKernel_eq_arc L h w (fun _ => z)
    rw [← legKernel_eq_blockKernel hL hh,legKernel_split] at ht
    rw [← mul_assoc];exact congrArg (· * F w) ht.symm
  refine lintegral_congr fun w => ?_
  rw [ENNReal.tsum_mul_right,← mul_assoc,← tsum_liftKernel hL hh w (fun _ => z)]
  simp only [liftKernel_eq]

lemma start (y : Space) (L : ℝ) {F : Leg j → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ w, F w ∂pinned y L j) = ∫⁻ X, F (Fin.cons y X) ∂Measure.pi fun _ => box L := by
  unfold pinned
  rw [lintegral_pi_cons _ hf]
  simp

lemma mass (hL : 0 < L) (hh : 0 < h) (y z : Space) (j : ℕ) :
    bridge L h y z (fun _ : Leg j => 1) = hop L ((j+1:ℕ)*h) y z := by
  unfold bridge
  rw [start _ _ (by fun_prop)]
  simp only [mul_one,lintegral_arc_cons hL hh hh]
  push_cast
  rw [add_mul,one_mul]

end Bulk.Canal
