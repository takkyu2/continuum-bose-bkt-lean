module

public import Bulk.PillarProgram

/-! # Counting leaf loss by failed ancestors at all levels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surge

open Block Wire Route Classical
open scoped ENNReal

variable {S T U : Finset Point} {b k i j l m t : ℕ} {x : Point}
    {p q c d : ℝ} {f g : (Point → Prop) → ℝ}

open Net Pillars

variable {M : Mask}

lemma scar_step (b j : ℕ) (M : Mask) (x : Point) :
    scar b M (j+1) x ≤ vol b (j+1) * loss (M (j+1)) x +
      ∑ y ∈ Node b x, scar b M j y := by
  by_cases h : M (j+1) x
  · simp only [scar,loss,ite_eq_left h,mul_zero,zero_add,leaves_on b h,
      Finset.card_biUnion (fun _ _ _ _ h => leaves_disjoint b M j h),Nat.cast_sum,
      Finset.sum_sub_distrib, Finset.sum_const,nsmul_eq_mul,node_card]
    rw [vol,vol,pow_succ']
    push_cast;exact le_rfl
  · rw [loss,ite_eq_right h,mul_one]
    have he := Finset.sum_nonneg (s := Node b x) (fun y _ => scar_nn b M j y)
    exact le_add_of_le_of_nonneg (sub_le_self _ (Nat.cast_nonneg _)) he

lemma one_step (b l j : ℕ) (M : Mask) :
    drain b M l (j+1) ≤ vol b (j+1) * (∑ x ∈ descend b l 0, loss (M (j+1)) x)
      + drain b M (l+1) j := by
  refine (Finset.sum_le_sum (fun x (_ : x ∈ descend b l 0) => scar_step b j M x)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,drain,sum_split b l 1]
  refine add_le_add le_rfl (Finset.sum_le_sum fun x _ => ?_)
  rw [show descend b 1 x = Node b x by
    rw [show 1 = Nat.succ 0 by rfl,descend_succ];ext; simp]

lemma all_steps (b l j : ℕ) (M : Mask) :
    drain b M l j ≤ ∑ i ∈ Finset.Icc 0 j,
      vol b i * (∑ x ∈ descend b (l+j-i) 0, loss (M i) x) := by
  induction j generalizing l with
  | zero =>
    simp only [Finset.Icc_self,Finset.sum_singleton,Nat.add_zero,Nat.sub_zero,size_zero,
      one_mul,drain]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h : M 0 x <;> simp [h,scar,loss]
  | succ j ih =>
    refine (one_step b l j M).trans ?_
    rw [Finset.sum_Icc_succ_top (by omega),Nat.add_sub_cancel,add_comm]
    refine add_le_add ?_ le_rfl
    simpa only [show l + (j+1) = l+1+j by omega] using ih (l+1)

end Bulk.Surge
