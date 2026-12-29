module

public import Bulk.ScanSplit
public import Bulk.ScanMeas

/-! # Counting bad endpoints without assuming independence across boxes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric

variable {f : Fee L r} {W : Fin n → Arm r} {x : Box k}

lemma number (l : ℕ) (x : Box k) :
    ((boxNear l {x}).card:ℝ) ≤ (2*(l:ℝ)+1)^3 := by
  exact_mod_cast (by simpa using FieldBound.card_boxNear_le l {x} :
    (boxNear l {x}).card ≤ (2*l+1)^3)

def burden (f : Fee L r) (U : Finset (Box k)) (A : ℝ) (W : Fin n → Arm r) :=
  total (takeEnds (alert f U A)) W

lemma count (f : Fee L r) (U : Finset (Box k)) (A : ℝ) (W : Fin n → Arm r) :
    (∑ x ∈ U, ((failed f A W x).card : ℝ)) ≤
      27 * (burden f U A W + burden f U A (W ∘ Fin.revPerm)) := by
  let y := takeEnds (alert (n:=n) f U A)
  have h₁ : burden f U A (W ∘ Fin.revPerm) = ∑ i, y i.rev (W ∘ Fin.revPerm) (W i) := by
    unfold burden total
    rw [← Equiv.sum_comp Fin.revPerm]
    simp [y]
  have h₂ (x : Box k) : ((failed f A W x).card:ℝ) =
      ∑ i, if i ∈ failed f A W x then (1:ℝ) else 0 := by simp
  simp_rw [h₂]
  rw [Finset.sum_comm,h₁]
  unfold burden total
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let S := U.filter fun x => i ∈ failed f A W x
  rw [← Finset.sum_filter]
  change (∑ _ ∈ S, (1:ℝ)) ≤ 27 * (y i W (W i) + y i.rev (W ∘ Fin.revPerm) (W i))
  have hs : S ⊆ boxNear 1 {boxOf L k (W i 0)} := by
    intro x hx
    exact mem_boxNear_symm (mem_filter.mp (mem_filter.mp hx).2).2.1
  have hc : (S.card : ℝ) ≤ 27 := by
    refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans ((number _ _).trans ?_)
    norm_num
  have hn : 0 ≤ y i W (W i) + y i.rev (W ∘ Fin.revPerm) (W i) :=
    add_nonneg (nonneg ..) (nonneg ..)
  refine (Finset.sum_le_sum (g:=fun _ => y i W (W i) + y i.rev (W ∘ Fin.revPerm) (W i))
    (fun x hx => either_score (mem_filter.mp hx).1 (mem_filter.mp hx).2)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hn

end Bulk.Scan
