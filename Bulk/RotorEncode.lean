module

public import Bulk.RotorCost
public import Bulk.RotorPanelBound
public import Bulk.RotorPanelTest

/-! # Encode a finite set of tests along each orbit -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift Batch
open scoped ENNReal

variable {X : Type} [MeasureSpace X] {R : X → X → Prop} {d s o : X → ℝ}
    {z : Space} {u n m : ℕ} {p q H A : ℝ} {F : X → ℝ → ℝ} {f g : ℝ → ℝ}

lemma encode (hz : Function.Injective (code z)) (hu : 1 ≤ u)
    (hF : Family z u R d F) (hH : 0 ≤ H) (hb : ∀ x t, F x t ≤ H)
    (ho : Measurable o) (hi : Still R o) (S : Finset Wind) (n : ℕ) :
    ∃ (f : ℝ → ℝ) (g : X → ℝ), Short z u f ∧ Measurable g ∧ Still R g ∧
      (∀ t, f t ≤ H+2) ∧ ∀ x, d x ≠ 0 → ∀ w ∈ S,
        f (o x + code z w - g x) = approx n (F x (o x + code z w)) := by
  obtain ⟨T⟩ := tags_exist z (S → ℕ)
  let P : Panel X z S n H := ⟨T,o,F,fun x => d x ≠ 0,hF.nn,hb,hH⟩
  refine ⟨P.cost,P.offset,⟨⟨P.cost_meas,P.cost_nn,⟨H+2,by positivity,P.cost_cap⟩,
    P.cost_floor hz hu hF.floor⟩,P.zero,P.finite_cost⟩,
    P.offset_meas ho hF.meas,?_,P.cost_cap,?_⟩
  · intro x y hy
    have he : P.index y = P.index x := by
      funext w
      simp only [Panel.index,P,hF.still x y hy,hi x y hy]
    rw [Panel.offset,Panel.offset,he,show P.home y = P.home x from hi x y hy]
  intro x hx w hw
  rw [show o x + code z w - P.offset x = P.spot x w by
    unfold Panel.offset Panel.spot
    change o x + _ - (o x - _) = _
    ring]
  exact P.record hz hx ⟨w,hw⟩

end Bulk.Roll
