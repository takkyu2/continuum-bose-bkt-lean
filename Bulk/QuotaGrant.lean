module

public import Bulk.QuotaDeposit

/-! # Removing the finite-range constraint on the test at a pair of endpoints -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift Batch
open scoped ENNReal

variable {z : Space} {u v j t s : ℕ} {f : ℝ → ℝ} {G : Type} {ω : G → ℝ}
    {a b : G → ℝ≥0∞} {U V : ℝ≥0∞}
open Filter Topology

lemma grant (hz : z 0 ≠ 0) (hu : 1 ≤ u)
    (hw : ∀ g, ω g ∈ Set.range (code z)) (hf : (∑' g, a g) ≠ ∞)
    (h : ∀ p, Short z u p → ∀ c, U ≤ ∑' g, a g * ENNReal.ofReal (p (ω g+c))) :
    Credits z u ω a U := by
  intro f hq
  obtain ⟨T⟩ := tags_exist z Unit
  let c := T.val ()
  have he : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  let M := ∑' g, a g * ENNReal.ofReal (f (ω g))
  have hl := (ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto _).comp he)
    (Or.inr hf)).const_add M
  rw [ENNReal.ofReal_zero,mul_zero,add_zero] at hl
  refine ge_of_tendsto' hl fun n => ?_
  refine (h _ (deposit_test hz hu hq c n) c).trans ?_
  change _ ≤ (∑' g, a g * ENNReal.ofReal (f (ω g))) + (∑' g, a g) * ENNReal.ofReal (1/((n:ℝ)+1))
  rw [← ENNReal.tsum_mul_right,← ENNReal.tsum_add]
  refine tsum_le_tsum fun g => ?_
  have ht : ω g+c ∉ Set.range (code z) := by
    obtain ⟨w,hw⟩ := hw g
    rintro ⟨v,hv⟩
    exact T.off () (w-v) (by rw [code_sub];change c+_=_;linarith)
  rw [deposit,if_neg ht,add_sub_cancel_right,← mul_add,
    ← ENNReal.ofReal_add (hq.nn _) (by positivity)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (approx_hi _ (hq.nn _))) _

end Bulk.Roll
