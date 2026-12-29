module

public import Bulk.RotorClock
public import Bulk.RotorPay
public import Bulk.TwistCounting

/-! # A trace lower bound for independent signed transports in many time blocks -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift Batch
open scoped ENNReal
open Bulk.Cut Bulk.Vector Bulk.Limit Bulk.Block
variable {v : Space → ℝ≥0∞} {L T : ℝ} {n m j r : ℕ}
open scoped Nat
open Bulk.GridLower

lemma time_grid (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    {t u : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hJ : t*(2*r) ≤ j)
    (z : Space) {δ : ℝ} (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (he : (t:ℝ)*δ ≤ 1/2)
    {W : (Fin n → Space) → (Fin n → Space) → ℝ≥0∞}
    (hW : Measurable (Function.uncurry W))
    (hE : ENNReal.ofReal (1-δ) * restMean v L T m j r (armsKernel (n:=n) v L T m j (2*r)) ≤
      restMean v L T m j r W)
    (hcut : ∀ f, Cost z u f → ∀ A b (g : (Fin n → Space) → ℝ), Measurable g →
      Still (Orbit L) g → W A b ≤ ∫⁻ y, middleDensity v L T m j r A b y *
        ENNReal.ofReal (f (line z L y - g y))) {p : ℝ → ℝ} (hp : Cost z (t*u) p) :
    ENNReal.ofReal (1/2:ℝ) * diagonal v L T m j n (fun _ => 1) ≤
      diagonal v L T m j n (fun u => p (projected z u)) := by
  have := isFiniteMeasure_cellVol hL n
  have hF : IsFold (move L) volume (cellVol L n) (n ! : ℝ≥0∞) := isFold_move hL n
  have hk := fun i => isInvariant_arms (n:=n) hv L hT m j i
  have f' : BoseGas2D.Gas.Cut.IsFold (move L) volume (cellVol L n) (n ! : ℝ≥0∞) :=
    ⟨hF.mul,hF.measurable,hF.fold,hF.ne_zero,hF.ne_top⟩
  have k' (i) : BoseGas2D.Gas.Cut.IsInvariantKernel (move (n:=n) L) (armsKernel v L T m j i) :=
    ⟨(hk i).measurable,(hk i).inv⟩
  let ω := fun g : Move n => projected z g.shift
  have hω (g h : Move n) : ω (g*h) = ω g + ω h := by
    have hx := level_move z hL (g*h) 0
    rw [hF.mul,level_move z hL,level_move z hL] at hx
    unfold ω
    linarith
  have hh : Covers z u ω (move L) (armsKernel v L T m j (2*r)) (mass (move L) W) := by
    refine ⟨Measurable.tsum fun g =>
      hW.comp (measurable_fst.prodMk ((hF.measurable g).comp measurable_snd)),?_⟩
    intro A B f hf
    exact open_cost hv hL hT hr z hf.meas (hcut f hf) A B
  rw [Bulk.Vector.plain]
  refine time_average (Y:=fun i => armsKernel v L T m j i)
    f' k' (Bulk.Vector.finite hv hL hT m j n) hω
    (fun i k hi hk' => arms_comp hv L hT m j hi hk' rfl)
    (by omega : 1 ≤ 2*r) ht (Nat.lt_succ_of_le hJ) hh hd hd1 he ?_ ?_ hp
  · change (∫⁻ A, P v L T m j n (j+1) A A ∂cellVol L n) ≠ ∞
    rw [← Bulk.Vector.plain,diagonal_eq hv hL hT m j isWeight_one (fun _ => zero_le_one)]
    exact ENNReal.mul_ne_top hF.ne_top ENNReal.ofReal_ne_top
  · have h1 := rest_pair hv hL hT m j r hW
    have h2 := rest_pair hv hL hT m j r (hk (2*r)).measurable
    unfold P Block.mass at h1 h2
    unfold BoseGas2D.Gas.Block.mass Block.mass
    rw [h1,h2,mul_left_comm]
    exact mul_le_mul_right hE _

end Bulk.Roll
