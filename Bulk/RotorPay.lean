module

public import Bulk.RotorKernel
public import Bulk.RotorOrbit

/-! # Conditional lower bounds for a segment with both its endpoints fixed -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift Batch
open scoped ENNReal
open Bulk.Cut Bulk.Vector Bulk.Limit Bulk.Block
variable {v : Space → ℝ≥0∞} {L T : ℝ} {n m j r : ℕ}

lemma open_cost (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    (hr : 1 ≤ r) (z : Space) {p : ℝ → ℝ} (hp : Measurable p)
    {W : (Fin n → Space) → (Fin n → Space) → ℝ≥0∞}
    (hcut : ∀ A b (g : (Fin n → Space) → ℝ), Measurable g → Still (Orbit L) g →
      W A b ≤ ∫⁻ y, middleDensity v L T m j r A b y *
        ENNReal.ofReal (p (line z L y - g y))) (A B : Fin n → Space) :
    (∑' g : Move n, W A (move L g B)) ≤
      ∑' g : Move n, armsKernel v L T m j (2*r) A (move L g B) *
        ENNReal.ofReal (p (projected z g.shift)) := by
  rw [split_weight hv hT m j hr (fun u => p (projected z u)) A B]
  have hF := isFold_move hL n
  have hK := isInvariant_arms (n:=n) hv L hT m j r
  have hl := measurable_level (n:=n) z L
  obtain ⟨Q,hQ,hQ',h⟩ := predict_to hF hK hK hl (level_move z hL) A B hp.ennreal_ofReal
    (fun i y => center z L A y + code z i)
    (fun i => (measurable_center z L A).add_const _)
    (fun i g y => by rw [center_invariant z hL A g y])
    (center_full z L A) (fun Y => Bulk.Vector.finite hv hL hT _ _ _ _ Y B)
  refine le_trans ?_ h
  let o := fun y => Q y + level z L A
  have ho : Measurable o := hQ.add_const _
  have hi : Still (Orbit L) o := by
    rintro x _ ⟨σ,v,rfl⟩
    exact congrArg (· + level z L A) (hQ' ⟨σ,v⟩ x)
  have hKA := IsInvariantKernel.measurable_right hK.measurable A
  have hm (g : Move n) : Measurable (fun y =>
      middleDensity v L T m j r A (move L g B) y * ENNReal.ofReal (p (line z L y-o y))) :=
    (hKA.mul (IsInvariantKernel.measurable_left hK.measurable _)).mul
      (hp.comp ((line_meas _ _).sub ho)).ennreal_ofReal
  refine (tsum_le_tsum fun g => hcut A (move L g B) o ho hi).trans_eq ?_
  rw [← lintegral_tsum fun g => (hm g).aemeasurable]
  refine lintegral_congr fun y => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun g => ?_
  rw [middleDensity,show line z L y - o y = level z L y - level z L A - Q y by
    unfold o; change level z L y - (Q y + level z L A) = _;ring]
  ac_rfl

end Bulk.Roll
