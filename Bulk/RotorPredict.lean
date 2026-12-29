module

public import Bulk.RotorAcross

/-! # Invariant prediction in an open segment between distinct anchors -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical
open scoped ENNReal
open Bulk.Cut RelayShift

variable {E G : Type} [MeasurableSpace E] [Group G] [Countable G]
  {act : G → E → E} {μ ν : Measure E} {c : ℝ≥0∞} {K R : E → E → ℝ≥0∞}

theorem predict_to (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K) (hR : IsInvariantKernel act R)
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {ω : G → ℝ} (hω : ∀ g X, ℓ (act g X) = ℓ X + ω g)
    {I : Type} [Countable I] [Nonempty I] (A B : E) {p : ℝ → ℝ≥0∞} (hp : Measurable p)
    (q : I → E → ℝ) (hq : ∀ i, Measurable (q i)) (iq : ∀ i g x, q i (act g x) = q i x)
    (hs : ∀ g y, ∃ i, q i y = ℓ y - ℓ A - ω g)
    (hfin : ∀ Y, ∑' g, R Y (act g B) ≠ ∞) :
    ∃ Q : E → ℝ, Measurable Q ∧ (∀ g x, Q (act g x) = Q x) ∧
      ∫⁻ y, K A y * p (ℓ y - ℓ A - Q y) * ∑' g, R y (act g B) ∂μ ≤
      ∫⁻ y, K A y * ∑' g, R y (act g B) * p (ω g) ∂μ := by
  let H (Q : E → ℝ) (y : E) := K A y * p (ℓ y - ℓ A - Q y) * ∑' g, R y (act g B)
  let V (y : E) := K A y * ∑' g, R y (act g B) * p (ω g)
  let P (i : I) (Y : E) := ∑' h, H (q i) (act h Y) ≤ ∑' h, V (act h Y)
  have hKA := IsInvariantKernel.measurable_right hK.measurable A
  have hRg : ∀ g, Measurable fun y => R y (act g B) := fun g =>
    IsInvariantKernel.measurable_left hR.measurable _
  have hH {Q : E → ℝ} (hQ : Measurable Q) : Measurable (H Q) :=
    (hKA.mul (hp.comp ((hℓ.sub_const _).sub hQ))).mul (Measurable.tsum hRg)
  have hV : Measurable V := hKA.mul (Measurable.tsum fun g => (hRg g).mul_const _)
  have hP (i) : MeasurableSet {Y | P i Y} :=
    measurableSet_le (Measurable.tsum fun h => (hH (hq i)).comp (hF.measurable h))
      (Measurable.tsum fun h => hV.comp (hF.measurable h))
  have iP (i g x) : P i (act g x) ↔ P i x := by
    unfold P
    rw [hF.tsum_act (H (q i)),hF.tsum_act V]
  obtain ⟨Q,hQ,hQ',hb⟩ := measurable_first q P hq hP iq iP
    (fun Y => across_orbit hF hR hω (K:=K) A B p q iq hs Y (hfin Y))
  refine ⟨Q,hQ,hQ',?_⟩
  change ∫⁻ y, H Q y ∂μ ≤ ∫⁻ y, V y ∂μ
  rw [← ENNReal.mul_le_mul_iff_right hF.ne_zero hF.ne_top,hF.fold _ (hH hQ),hF.fold _ hV]
  refine lintegral_mono fun Y => ?_
  obtain ⟨i,hi,h⟩ := hb Y
  exact le_trans (le_of_eq (tsum_congr fun g => by unfold H;rw [hQ',h,iq])) hi

end Bulk.Roll
