module

public import Bulk.WireAvoid

/-! # Testing the information bound with a regularized indicator -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire

variable {ι : Type*} [DecidableEq ι]

open Real (log)

def probe (P T : Finset ι) (x δ : ℝ) (π : Perm ι) (j : ι) :=
  if j ∈ T then (ink π P T j + δ) / (x + δ) else 1

variable {E T P : Finset ι} {π : Perm ι} {x δ : ℝ}

lemma local_probe (P T : Finset ι) (hx : 0 ≤ x) (hd : 0 < δ) :
    LocalTest P (probe P T x δ) := by
  intro π i _
  constructor
  · unfold probe
    split
    · exact div_pos (add_pos_of_nonneg_of_pos (ink_mem _ _ _ _).1 hd) (by positivity)
    · exact one_pos
  · intro a b h
    simp only [probe,h.ink T]

lemma score_probe (ht : T ⊆ P) (x δ : ℝ) (π : Perm ι) :
    success P T π * score P (probe P T x δ) π =
    success P T π * (T.card * log ((1 + δ)/(x + δ))) := by
  classical
  by_cases ha : ∀ i ∈ T, ink π P T i = 1
  · congr 1
    rw [score, ← nsmul_eq_mul,← Finset.sum_const]
    refine (Finset.sum_subset ht (f := fun j => log (probe P T x δ π j))
      (fun j _ hj => by simp [probe,hj])).symm.trans ?_
    exact Finset.sum_congr rfl fun j hj => by simp [probe,hj,ha j hj]
  · simp [success,ha]

lemma charge_probe (ht : T ⊆ P) (x δ : ℝ) (π : Perm ι) :
    charge P (probe P T x δ) π =
    (returned P T π + T.card * δ)/(x+δ) - T.card := by
  rw [charge]
  calc
    _ = ∑ j ∈ P, (probe P T x δ π j - 1) := by simp [Finset.sum_sub_distrib]
    _ = ∑ j ∈ T, (probe P T x δ π j - 1) :=
      (Finset.sum_subset ht (fun j _ hj => by simp [probe,hj])).symm
    _ = ∑ j ∈ T, ((ink π P T j + δ) / (x+δ) - 1) :=
      Finset.sum_congr rfl fun j hj => by simp [probe,hj]
    _ = _ := by simp [returned,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib]

end Bulk.Wire
