module

public import Bulk.WireFree

/-! # Arc and cycle scores from Cramer's rule -/

@[expose] public section
noncomputable section

open Equiv Matrix
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {π : Perm ι} {P : Finset ι}

def suffix (π : Perm ι) (P : Finset ι) (x : ι → ℝ) := (cut π P).cramer x

def cost (π : Perm ι) (P : Finset ι) (x : ι → ℝ) :=
  2 * (x ⬝ᵥ (cut π P).cramer x) - (cut π P).det * ∑ i, x i^2

lemma Covered.recurrence (h : Covered π P) (x : ι → ℝ) (i : ι) :
    suffix π P x i = x i + (if i ∈ P then 0 else suffix π P x (π i)) := by
  have he : cut π P *ᵥ suffix π P x = x := by
    rw [suffix,cramer_eq_adjugate_mulVec,mulVec_mulVec,mul_adjugate,det_one h,one_smul,one_mulVec]
  have hi := congrFun he i
  rw [cut_vec] at hi
  linarith

/-- Reverse summation along each arc gives the undamped energy on the marked outputs. -/
theorem Covered.cost_eq (h : Covered π P) (x : ι → ℝ) :
    cost π P x = ∑ i ∈ P, suffix π P x (π i)^2 := by
  let y := suffix π P x
  have he (i : ι) : 2 * (x i * y i) - x i^2 =
      y i^2 - y (π i)^2 + if i ∈ P then y (π i)^2 else 0 := by
    have hy : y i = x i + (if i ∈ P then 0 else y (π i)) := h.recurrence x i
    by_cases hi : i ∈ P <;> simp only [hi, ↓reduceIte] at hy ⊢ <;> rw [hy] <;> ring
  have hp : ∑ i, y (π i)^2 = ∑ i, y i^2 := Equiv.sum_comp π (fun i => y i^2)
  rw [cost,det_one h,one_mul]
  change 2 * (∑ i, x i * y i) - _ = _
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hp,sub_self,zero_add,
    ← Finset.sum_filter]
  simp [y]

/-- The cyclic sum of a score equals the sum of all marked arc scores in that cycle. -/
theorem Covered.balance (h : Covered π P) (x f : ι → ℝ) (hf : ∀ i, f (π i) = f i) :
    ∑ i, f i * x i = ∑ i ∈ P, f i * suffix π P x (π i) := by
  let y := suffix π P x
  have he (i : ι) : f i * x i =
      f i * y i - f (π i) * y (π i) + if i ∈ P then f i * y (π i) else 0 := by
    have hy : y i = x i + (if i ∈ P then 0 else y (π i)) := h.recurrence x i
    rw [hf,hy]
    split_ifs <;> ring
  have hp : ∑ i, f (π i) * y (π i) = ∑ i, f i * y i :=
    Equiv.sum_comp π (fun i => f i * y i)
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hp,sub_self,zero_add,
    ← Finset.sum_filter]
  simp [y]

open Classical in
theorem Free.cost_eq {a : ι} (ha : Free π P a) (x : ι → ℝ) :
    cost π P x = if Covered π (insert a P) then
      2 * (∑ i, if π.SameCycle a i then x i else 0)^2 else 0 := by
  rw [cost, ha.pairing, ha.det,zero_mul,sub_zero]
  split_ifs with he
  · rw [det_one he,one_mul]
  · rw [det_zero he,zero_mul,mul_zero]

theorem cost_nn (π : Perm ι) (P : Finset ι) (x : ι → ℝ) : 0 ≤ cost π P x := by
  by_cases h : Covered π P
  · rw [h.cost_eq]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · obtain ⟨i,hi⟩ := not_covered.mp h
    rw [hi.cost_eq]
    split_ifs <;> positivity

end Bulk.Wire
