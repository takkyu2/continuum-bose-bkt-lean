module

public import Bulk.ShiftSplit
public import Bulk.GridLowerWeights

/-! # Unlabelled cut prices are lower bounds on a diagonal cost -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Classical
open scoped ENNReal
open Bulk.Cut

open Bulk.Vector Bulk.Limit Bulk.Block
variable {v : Space → ℝ≥0∞} {L T : ℝ} {n m j r : ℕ}

open GridLower

lemma cost_diagonal (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    (hr : 1 ≤ r) (hrj : 2*r ≤ j) (z : Space) {p : ℝ → ℝ} (hp : Measurable p)
    {W : (Fin n → Space) → (Fin n → Space) → ℝ≥0∞}
    (hcut : ∀ A b (g : (Fin n → Space) → ℝ), Measurable g →
      (∀ y (σ : Equiv.Perm (Fin n)) (u : Fin n → Fin 3 → ℤ),
        g (fun i => y (σ i) + period L (u i)) = g y) →
      W A b ≤ ∫⁻ y, middleDensity v L T m j r A b y *
        ENNReal.ofReal (p (level z L y - level z L A - g y))) :
    restMean v L T m j r W ≤ diagonal v L T m j n (fun u => p (projected z u)) := by
  rw [split_sum hv hT m j hr hrj]
  refine lintegral_mono fun A => ?_
  have hF := isFold_move hL n
  have hK := isInvariant_arms (n:=n) hv L hT m j r
  have hR := isInvariant_arms (n:=n) hv L hT m j (j+1-r)
  have hl := measurable_level (n:=n) z L
  obtain ⟨Q,hQ,hQ',h⟩ := predict hF hK hR hl (level_move z hL) A hp.ennreal_ofReal
    (fun i y => center z L A y + code z i)
    (fun i => (measurable_center z L A).add_const _)
    (fun i g y => by rw [center_invariant z hL A g y])
    (center_full z L A) (fun Y => Bulk.Vector.finite hv hL hT _ _ _ _ Y A)
  have hd : Measurable fun y => ENNReal.ofReal (p (level z L y - level z L A - Q y)) :=
    (hp.comp ((hl.sub_const _).sub hQ)).ennreal_ofReal
  rw [← lintegral_rest hv hT m j r hr hrj hd A] at h
  exact le_trans (lintegral_mono fun b => mul_le_mul_right
    (hcut A b Q hQ (fun y σ u => hQ' ⟨σ,u⟩ y)) _) h

end Bulk.RelayShift
