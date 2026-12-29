module

public import Bulk.SheetPay

/-! # A lower bound on the weight of a planar winding test after time composition -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sheet

open MeasureTheory Classical
open scoped ENNReal Nat
open Cut Phase Block Limit GridLower
variable {v : ℝ → ℝ≥0∞} {L T : ℝ} {n m j r : ℕ}

lemma time_grid (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    {t u : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hJ : t*(2*r) ≤ j)
    (z : Plane) (hz : z 0 ≠ 0) (hu : 1 ≤ u)
    {W : (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞}
    (hW : Measurable (Function.uncurry W))
    (hE : ENNReal.ofReal (3/4:ℝ) * restMean v L T m j r (armsKernel (n:=n) v L T m j (2*r)) ≤
      restMean v L T m j r W)
    (hcut : ∀ p, Bulk.Roll.Short (pad z) u p → ∀ A b (g : (Fin n → Plane) → ℝ), Measurable g → (∀ y (σ : Perm (Fin n)) (u : Fin n → Fin 2 → ℤ),
        g (fun i => y (σ i) + period L (u i)) = g y) →
      W A b ≤ ∫⁻ y, middleDensity v L T m j r A b y *
        ENNReal.ofReal (p (level z L y - g y))) {p : ℝ → ℝ}
    (hp : Bulk.Roll.Cost (pad z) (((t+1)/2)*u) p) :
    ENNReal.ofReal (1/2:ℝ) * diagonal v L T m j n (fun _ => 1) ≤
      diagonal v L T m j n (fun u => p (projected z u)) := by
  have := isFiniteMeasure_cellVol hL n
  have hF : IsFold (move L) volume (cellVol L n) (n ! : ℝ≥0∞) := isFold_move hL n
  have hk := fun i => isInvariant_arms (n:=n) hv L hT m j i
  let ω := fun g : Move n => projected z g.shift
  have hω (g h : Move n) : ω (g*h) = ω g + ω h := by
    have hx := level_move z hL (g*h) 0
    rw [hF.mul,level_move z hL,level_move z hL] at hx
    unfold ω
    linarith
  have hh := cover hv hL hT hr hz hu hW hcut
  rw [plain]
  refine Bulk.Roll.quota_average (Y:=fun i => armsKernel v L T m j i)
    hF hk (Phase.finite hv hL hT m j n) hω
    (fun i k hi hk' => arms_comp hv L hT m j hi hk' rfl)
    (by omega : 1 ≤ 2*r) ht (Nat.lt_succ_of_le hJ) hh ?_ ?_ hp
  · change (∫⁻ A, P v L T m j n (j+1) A A ∂cellVol L n) ≠ ∞
    rw [← plain,diagonal_eq hv hL hT m j isWeight_one (fun _ => zero_le_one)]
    exact ENNReal.mul_ne_top hF.ne_top ENNReal.ofReal_ne_top
  · have h1 := rest_pair hv hL hT m j r hW
    have h2 := rest_pair hv hL hT m j r (hk (2*r)).measurable
    unfold P at h1 h2
    rw [h1,h2,mul_left_comm]
    exact mul_le_mul_right hE _

end BoseGas2D.Gas.Sheet
