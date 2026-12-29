module

public import Bulk.HavenDegree

/-! # A low edge average controls atypical conditional contacts -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Haven
open MeasureTheory Finset Activity Classical
open scoped ENNReal
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {M : Net ι Ω} {q D ε : ℝ} {i j : ι}


structure Sparse (M : Net ι Ω) (q D : ℝ) : Prop where
  pos : 0 < q
  half : q ≤ 1/2
  size : 1 ≤ D
  joint : Joint M
  off : ∀ i x j, ¬ M.G.Adj i j → ∀ y, M.w i x j y = 1
  degree : ∀ i, ((M.G.neighborFinset i).card:ℝ) ≤ D
  edge : ∀ i j, M.G.Adj i j → ∫ x, strike M i j x ∂M.μ i ≤ price q D

lemma add (h : ((M.G.neighborFinset i).card:ℝ) ≤ D)
    {f : ι → ℝ} (hε : 0 ≤ ε) (he : ∀ j, M.G.Adj i j → f j ≤ ε) :
    ∑ j ∈ M.G.neighborFinset i, f j ≤ D * ε := by
  refine le_trans (sum_le_sum fun j hj => he j ((SimpleGraph.mem_neighborFinset _ _ _).mp hj)) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h hε

lemma Sparse.single (h : Sparse M q D) (i : ι) :
    ∫ x, charge M D i x ∂M.μ i ≤ price q D := by
  have hd := zero_lt_one.trans_le h.size
  unfold charge total
  rw [integral_div,integral_finsetSum _ (fun j hj => h.joint.int
    ((SimpleGraph.mem_neighborFinset _ _ _).mp hj)),div_le_iff₀ hd,mul_comm]
  exact add (h.degree i) (price_pos h.pos hd).le (h.edge i)

lemma Sparse.budget (h : Sparse M q D) : Budget M q D (charge M D) := by
  have hd := zero_lt_one.trans_le h.size
  have hp := price_pos h.pos hd
  have he : D * price q D = rare q D := by rw [price,mul_div_cancel₀ _ hd.ne']
  refine ⟨h.pos,h.half,hd,h.off,fun i => (h.joint.row i).div_const D,
    fun i x => div_nonneg (total_bound (h.degree i) x).1 hd.le,?_,?_,?_,?_⟩
  · intro i x
    exact ((div_le_one hd).mpr (total_bound (h.degree i) x).2).trans (by norm_num)
  · intro i
    exact (h.single i).trans ((le_mul_of_one_le_left hp.le h.size).trans_eq he)
  · intro i
    exact (add (h.degree i) hp.le (fun j _ => h.single j)).trans_eq he
  intro i
  filter_upwards with x
  change total M i x ≤ allowance q + D * (total M i x / D)
  rw [mul_div_cancel₀ _ hd.ne']
  exact le_add_of_nonneg_left (allowance_pos h.pos).le

theorem Sparse.shield (h : Sparse M q D) : Shield M q (cover q D (charge M D)) :=
  h.budget.shield

end Bulk.Haven
