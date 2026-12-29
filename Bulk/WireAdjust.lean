module

public import Bulk.WireLocal

/-! # Price of changing one bit of a path-local test -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire

variable {ι : Type*} [DecidableEq ι]

open Classical
open Real (log)

variable {P T : Finset ι} {B : Perm ι → ι → ℝ} {m s : ℝ}

lemma LocalTest.score_adjust (hB : LocalTest P B) (a b : ι) (hm : 0 < m) (hs : 0 < s)
    (π : Perm ι) :
    score P (Wire.adjust P B a b m s) π = score P B π +
      ((touches π P a b).card:ℝ) * (log m - log s) := by
  have hl : ((touches π P a b).card:ℝ) * (log m - log s) =
      ∑ j ∈ P, if ¬Quiet π P j a b then (log m - log s) else 0 := by
    rw [← Finset.sum_filter]; simp [touches,mul_sub]
  rw [hl,score,score,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases h : Quiet π P j a b
  · simp [Wire.adjust,h]
  · simp [Wire.adjust,h,Real.log_mul (hB π j hj).1.ne' (div_pos hm hs).ne',
      Real.log_div hm.ne' hs.ne']

omit [DecidableEq ι] in
lemma cost_adjust (P : Finset ι) (B : Perm ι → ι → ℝ) (a b : ι) (m : ℝ)
    (hs : 0 < s) (π : Perm ι) :
    s * charge P (Wire.adjust P B a b m s) π =
      m * charge P B π + (s-m) * stay P B a b π := by
  have he (j : ι) : s * Wire.adjust P B a b m s π j =
      m * B π j + (s-m) * (if Quiet π P j a b then B π j else 0) := by
    unfold Wire.adjust
    split
    · ring
    · field_simp; ring
  unfold charge stay
  simp only [mul_sub,Finset.mul_sum,he,Finset.sum_add_distrib]
  ring

lemma LocalTest.gap_adjust (hB : LocalTest P B) (T : Finset ι) (a b : ι)
    (hm : 0 < m) (hs : 0 < s) (π : Perm ι) :
    gap P T B m π = gap P T (Wire.adjust P B a b m s) s π +
      (s-m) * stay P B a b π -
      (2 * success P T π + slack P T a b π) * (log s - log m) := by
  unfold gap slack
  rw [hB.score_adjust a b hm hs, cost_adjust P B a b m hs]
  ring

end Bulk.Wire
