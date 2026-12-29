module

public import Bulk.ActivityBudget

/-! # An exceptional-occupation sufficient condition -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Activity

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas BoseGas2D.Gas.Expansion

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

structure Budget (M : Net ι Ω) (q D : ℝ) (b : ι → Ω → ℝ) : Prop where
  pos : 0 < q
  half : q ≤ 1/2
  size : 0 < D
  off : ∀ i x j, ¬ M.G.Adj i j → ∀ y, M.w i x j y = 1
  int : ∀ i, Integrable (b i) (M.μ i)
  nn : ∀ i x, 0 ≤ b i x
  le : ∀ i x, b i x ≤ 2
  single : ∀ i, ∫ x, b i x ∂M.μ i ≤ rare q D
  joint : ∀ i, ∑ j ∈ M.G.neighborFinset i, ∫ x, b j x ∂M.μ j ≤ rare q D
  cost : ∀ i, ∀ᵐ x ∂M.μ i, ∑ j ∈ M.G.neighborFinset i, ∫ y, 1-M.w i x j y ∂M.μ j ≤
    allowance q+D*b i x

variable {M : Net ι Ω} {q D : ℝ} {b : ι → Ω → ℝ}

def cover (q D : ℝ) (b : ι → Ω → ℝ) (i : ι) (x : Ω) := 1+q/4+slope q D*b i x

lemma Budget.one_edge (h : Budget M q D b) (i : ι) (x : Ω) (j : ι) :
    ∫ y, (1-M.w i x j y) * cover q D b j y ∂M.μ j ≤
      (1+q/4)*(∫ y, 1-M.w i x j y ∂M.μ j) + slope q D * ∫ y, b j y ∂M.μ j := by
  have hq := h.pos
  have hd := slope_pos h.pos h.size
  have hn (y) : 0 ≤ 1-M.w i x j y := sub_nonneg.mpr (M.wr _ _ _ _).2
  have hl (y) : 1-M.w i x j y ≤ 1 := sub_le_self _ (M.wr _ _ _ _).1
  have he : Integrable (fun y => 1-M.w i x j y) (M.μ j) :=
    (integrable_const (1:ℝ)).mono' ((measurable_const.sub (M.wm i x j)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (hn y)]; exact hl y)
  have hi : Integrable (cover q D b j) (M.μ j) :=
    (integrable_const _).add ((h.int j).const_mul _)
  have hi' : Integrable (fun y => (1-M.w i x j y)*cover q D b j y) (M.μ j) := by
    refine hi.mono' (he.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    filter_upwards with y
    have hc : 0 ≤ cover q D b j y := by have := h.nn j y;unfold cover;positivity
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn y) hc)]
    exact mul_le_of_le_one_left hc (hl y)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (he.const_mul _) ((h.int j).const_mul _)]
  refine integral_mono hi' ((he.const_mul _).add ((h.int j).const_mul _)) fun y => ?_
  dsimp [cover]
  linarith only [mul_le_of_le_one_left (mul_nonneg hd.le (h.nn j y)) (hl y)]

lemma Budget.shield (h : Budget M q D b) : Shield M q (cover q D b) := by
  have hq := h.pos
  have hd := slope_pos h.pos h.size
  refine ⟨hq, fun i => (integrable_const _).add ((h.int i).const_mul _), ?_, ?_, ?_⟩
  · intro i x;unfold cover
    linarith [mul_nonneg hd.le (h.nn i x)]
  · intro i
    unfold cover
    rw [integral_add (integrable_const _) ((h.int i).const_mul _),integral_const,
      probReal_univ, one_smul, integral_const_mul]
    linarith [(budget_mean h.pos h.size (h.single i)).1]
  · intro i
    filter_upwards [h.cost i] with x hx
    refine le_trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 2/q)))
      (budget_cost h.pos h.half h.size (h.nn i x) (h.le i x))
    rw [← Finset.sum_subset (Finset.subset_univ (M.G.neighborFinset i)) (fun j _ hj => ?_)]
    · refine le_trans (Finset.sum_le_sum fun j _ => h.one_edge i x j) ?_
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
        (budget_mean h.pos h.size (h.joint i)).2
    · rw [SimpleGraph.mem_neighborFinset] at hj
      simp [h.off i x j hj]

end Bulk.Activity
