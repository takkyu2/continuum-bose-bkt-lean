module

public import Bulk.ActivityPositive
public import Bulk.ActivityRare

/-! # Averaged two-path deficits suffice at bounded degree -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Haven
open MeasureTheory Finset Activity Classical
open scoped ENNReal
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {M : Net ι Ω} {q D ε : ℝ} {i j : ι}


def strike (M : Net ι Ω) (i j : ι) (x : Ω) :=
  ∫ y, 1 - M.w i x j y ∂M.μ j

def total (M : Net ι Ω) (i : ι) (x : Ω) :=
  ∑ j ∈ M.G.neighborFinset i, strike M i j x

def charge (M : Net ι Ω) (D : ℝ) (i : ι) (x : Ω) := total M i x / D

def price (q D : ℝ) := rare q D / D

lemma price_pos (hq : 0 < q) (hd : 0 < D) : 0 < price q D := div_pos (rare_pos hq hd) hd

lemma strike_bound (M : Net ι Ω) (i j : ι) (x : Ω) :
    0 ≤ strike M i j x ∧ strike M i j x ≤ 1 := by
  have hn (y) : 0 ≤ 1-M.w i x j y := sub_nonneg.mpr (M.wr _ _ _ _).2
  have hl (y) : 1-M.w i x j y ≤ 1 := sub_le_self _ (M.wr _ _ _ _).1
  have he : Integrable (fun y => 1-M.w i x j y) (M.μ j) :=
    (integrable_const (1:ℝ)).mono' ((measurable_const.sub (M.wm i x j)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (hn y)]; exact hl y)
  refine ⟨integral_nonneg hn, (integral_mono he (integrable_const 1) hl).trans_eq ?_⟩
  simp

lemma total_bound (h : ((M.G.neighborFinset i).card:ℝ) ≤ D) (x : Ω) :
    0 ≤ total M i x ∧ total M i x ≤ D := by
  refine ⟨sum_nonneg fun j _ => (strike_bound M i j x).1,le_trans ?_ h⟩
  simpa [total] using (sum_le_sum (s:=M.G.neighborFinset i) fun j _ => (strike_bound M i j x).2)

def Joint (M : Net ι Ω) :=
  ∀ i j, M.G.Adj i j → Measurable (fun w : Ω × Ω => M.w i w.1 j w.2)

lemma Joint.int (hm : Joint M) (hij : M.G.Adj i j) : Integrable (strike M i j) (M.μ i) := by
  have hh : Measurable (strike M i j) :=
    (((measurable_const (a:=(1:ℝ))).sub (hm i j hij)).stronglyMeasurable.integral_prod_right' (ν:=M.μ j)).measurable
  refine (integrable_const (1:ℝ)).mono' hh.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (strike_bound M i j x).1]
  exact (strike_bound M i j x).2

lemma Joint.row (hm : Joint M) (i : ι) : Integrable (total M i) (M.μ i) :=
  integrable_finsetSum _ fun j hj => hm.int ((SimpleGraph.mem_neighborFinset _ _ _).mp hj)

end Bulk.Haven
