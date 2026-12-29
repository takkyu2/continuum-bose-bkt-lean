module

public import Bulk.ActivityInsert

/-! # Weighted criterion for an integrated expansion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Activity

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas BoseGas2D.Gas.Expansion

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- The weight may be large on exceptional paths provided both the mean and
the sum of the weighted contacts are controlled. -/
structure Shield (M : Net ι Ω) (q : ℝ) (W : ι → Ω → ℝ) : Prop where
  pos : 0 < q
  int : ∀ i, Integrable (W i) (M.μ i)
  one : ∀ i x, 1 ≤ W i x
  mean : ∀ i, ∫ x, W i x ∂M.μ i ≤ 1+q/2
  local_bound : ∀ i, ∀ᵐ x ∂M.μ i,
    Real.exp (2/q * ∑ j, ∫ y, (1-M.w i x j y) * W j y ∂M.μ j) ≤ W i x

variable (M : Net ι Ω) (W : ι → Ω → ℝ)

def Net.loss (f : ι → Ω → ℝ) (i : ι) := ∫ x, (1-f i x)*W i x ∂M.μ i

def Net.extra (q : ℝ) (f : ι → Ω → ℝ) (S : Finset ι) :=
  Real.exp (2/q * ∑ i ∈ S, M.loss W f i)

variable {f g : ι → Ω → ℝ} {i : ι} {U S : Finset ι} {q : ℝ}

lemma Net.loss_one (i : ι) : M.loss W 1 i = 0 := by simp [Net.loss]

lemma Net.extra_one (q : ℝ) (S : Finset ι) : M.extra W q 1 S = 1 := by
  simp [Net.extra, M.loss_one]

lemma Net.extra_pos (q : ℝ) (f : ι → Ω → ℝ) (U : Finset ι) : 0 < M.extra W q f U :=
  Real.exp_pos _

variable {M W}

lemma Shield.nn (h : Shield M q W) (i : ι) (x : Ω) : 0 ≤ W i x :=
  zero_le_one.trans (h.one i x)

lemma Shield.loss_nn (h : Shield M q W) (hf : Test f) (i : ι) : 0 ≤ M.loss W f i :=
  integral_nonneg fun x => mul_nonneg (sub_nonneg.mpr (hf.le i x)) (h.nn i x)

lemma Shield.budget (h : Shield M q W) (hf : Test f) (U : Finset ι) :
    1 ≤ M.extra W q f U :=
  Real.one_le_exp (mul_nonneg (div_nonneg (by norm_num) h.pos.le)
    (Finset.sum_nonneg fun i _ => h.loss_nn hf i))

lemma Shield.integrable (h : Shield M q W) (hf : Test f) (i : ι) :
    Integrable (fun x => (1-f i x)*W i x) (M.μ i) := by
  refine (h.int i).mono' ((measurable_const.sub (hf.meas i)).aestronglyMeasurable.mul
    (h.int i).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (hf.le i x)) (h.nn i x))]
  exact mul_le_of_le_one_left (h.nn i x) (sub_le_self _ (hf.nn i x))

lemma Shield.edge (h : Shield M q W) (hf : Test f) (i j : ι) (x : Ω) :
    M.loss W (M.add f i x) j ≤ M.loss W f j + M.loss W (M.w i x) j := by
  have hg : Test (M.w i x) :=
    ⟨M.wm i x,fun k y => (M.wr i x k y).1,fun k y => (M.wr i x k y).2⟩
  unfold Net.loss
  rw [← integral_add (h.integrable hf j) (h.integrable hg j)]
  refine integral_mono (h.integrable (hf.add M i x) j)
    ((h.integrable hf j).add (h.integrable hg j)) (fun y => ?_)
  simp only [Pi.add_apply,Net.add]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [hf.le j y,hg.le j y]) (h.nn j y)

lemma Shield.extra_add (h : Shield M q W) (hf : Test f) (S : Finset ι) (i : ι) :
    ∀ᵐ x ∂M.μ i, M.extra W q (M.add f i x) S ≤ M.extra W q f S * W i x := by
  filter_upwards [h.local_bound i] with x hx
  have hg : Test (M.w i x) :=
    ⟨M.wm i x,fun k y => (M.wr i x k y).1,fun k y => (M.wr i x k y).2⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (M.extra_pos _ _ _ _).le)
  unfold Net.extra
  rw [← Real.exp_add,← mul_add,Real.exp_le_exp]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) h.pos.le)
  have ht := Finset.sum_le_sum (s := S) (fun j _ => h.edge hf i j x)
  rw [Finset.sum_add_distrib] at ht
  exact ht.trans (add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun j _ _ => h.loss_nn hg j)) _)

lemma Shield.step (h : Shield M q W) (hi : i ∉ S) (f : ι → Ω → ℝ) :
    (2/q * M.loss W f i) * M.extra W q f S ≤
      M.extra W q f (insert i S) - M.extra W q f S := by
  unfold Net.extra
  rw [Finset.sum_insert hi,mul_add,Real.exp_add,le_sub_iff_add_le]
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (2/q * M.loss W f i))
    (Real.exp_pos (2/q * ∑ j ∈ S, M.loss W f j)).le

end Bulk.Activity
