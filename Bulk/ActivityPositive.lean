module

public import Bulk.ActivityStable
public import Bulk.ActivityIdentity

/-! # An expansion with a variable majorant and no degree penalty -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Activity

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas BoseGas2D.Gas.Expansion

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

variable {M : Net ι Ω} {f g : ι → Ω → ℝ} {i : ι} {U S : Finset ι} {q : ℝ} {W : ι → Ω → ℝ}

theorem Shield.expansion (h : Shield M q W) (hq1 : q ≤ 1/2) :
    (∀ S, 0 < expansionWeight M.μ M.G M.d q S) ∧
    (∫ x, ∏ e ∈ M.G.edgeFinset, (1 - M.d e x) ∂Measure.pi M.μ =
        ∑ S : Finset ι, q ^ S.card * (1 - q) ^ (Fintype.card ι - S.card) *
          expansionWeight M.μ M.G M.d q S) ∧
    ∀ A : Finset ι, ∑ S : Finset ι with A ⊆ S,
        q ^ S.card * (1 - q) ^ (Fintype.card ι - S.card) * expansionWeight M.μ M.G M.d q S ≤
      (3 * q) ^ A.card * ∫ x, ∏ e ∈ M.G.edgeFinset, (1 - M.d e x) ∂Measure.pi M.μ := by
  have hq := h.pos
  have hp (S : Finset ι) : 0 < expansionWeight M.μ M.G M.d q S := by
    apply pos_of_mul_pos_right _ (pow_nonneg hq.le S.card)
    rw [← M.identity q hq]
    exact (h.stable S).pos
  have hid := expansion_identity M.μ M.G M.dm M.dr hq
  refine ⟨hp,hid,fun A => ?_⟩
  rw [hid]
  refine sum_superset_le hq.le hq1 hp (fun S i hi => ?_) A
  have hu := (h.stable S).upper i hi
  rw [M.identity q hq,M.identity q hq] at hu
  refine le_of_mul_le_mul_left ?_ (pow_pos hq S.card)
  refine hu.trans (le_of_eq ?_)
  have hc := Finset.card_erase_add_one hi
  rw [← hc,pow_succ]
  ring

end Bulk.Activity
