module

public import Bulk.ActivityRatio

/-! # Changing a single activity in the presence of earlier external fields -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Activity

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas BoseGas2D.Gas.Expansion

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

variable {M : Net ι Ω} {f g : ι → Ω → ℝ} {i : ι} {U S : Finset ι} {q : ℝ} {W : ι → Ω → ℝ}

lemma Shield.site (h : Shield M q W) (ih : Before M q W U)
    (hf : Test f) (hg : Test g) (hi : i ∈ U) (ho : f i = 1)
    (he : ∀ j ∈ U.erase i, f j = g j) :
    |M.R q g U - M.R q f U| ≤
      M.loss W g i * M.extra W q f (U.erase i) * M.R q 1 (U.erase i) := by
  let S := U.erase i
  have hs := ih _ (Finset.erase_ssubset hi)
  have he' (x : Ω) : M.R q (M.add g i x) S = M.R q (M.add f i x) S :=
    M.R_congr (f := M.add g i x) (g := M.add f i x) (U := S) fun j hj => by
      funext y; simp only [Net.add,he j hj]
  let r := fun x => M.R q (M.add f i x) S
  have hint₁ : Integrable r (M.μ i) := by
    simpa only [r,S,ho,Pi.one_apply,one_mul] using (M.insertion q hf (Finset.notMem_erase i U)).1
  have hint₂ : Integrable (fun x => g i x * r x) (M.μ i) := by
    have hz := (M.insertion q hg (Finset.notMem_erase i U)).1
    change Integrable (fun x => g i x * M.R q (M.add g i x) S) (M.μ i) at hz
    simp_rw [he'] at hz
    exact hz
  have hh : M.R q f U - M.R q g U = ∫ x, (1 - g i x)*r x ∂M.μ i := by
    rw [M.rec_site q hf hi,M.rec_site q hg hi, M.R_congr he, sub_sub_sub_cancel_right]
    change (∫ x, f i x * r x ∂M.μ i) - (∫ x, g i x * M.R q (M.add g i x) S ∂M.μ i) = _
    simp_rw [ho,Pi.one_apply,one_mul,he']
    rw [← integral_sub hint₁ hint₂]
    simp [sub_mul]
  rw [abs_sub_comm,hh,Net.loss, ← integral_mul_const,← integral_mul_const]
  have hint : Integrable (fun x => (1-g i x) * r x) (M.μ i) := by
    convert hint₁.sub hint₂ using 1
    funext t; simp [sub_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae hint.abs
    (((h.integrable hg i).mul_const _).mul_const _) ?_)
  filter_upwards [h.extra_add hf S i] with x hx
  have h0 : 0 ≤ 1-g i x := sub_nonneg.mpr (hg.le _ _)
  have ht : |r x| ≤ M.extra W q f S * W i x * M.R q 1 S :=
    (hs.abs (hf.add M i x)).trans
      (mul_le_mul_of_nonneg_right hx hs.pos.le)
  rw [abs_mul,abs_of_nonneg h0]
  refine (mul_le_mul_of_nonneg_left ht h0).trans_eq ?_
  unfold S;ring

end Bulk.Activity
