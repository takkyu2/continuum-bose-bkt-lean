module

public import Bulk.ReefTrail
public import Bulk.ReefSingle

/-! # Deleting the initial label from the outgoing permutation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open Finset
open scoped ENNReal Nat
variable {ι : Type} [DecidableEq ι] {π τ : Perm ι} {i : ι} {n k j : ℕ}

def front (i : Fin n) (τ : Perm (Fin n)) : Perm (Fin (n+1)) :=
  Perm.decomposeFin.symm (i.succ,τ)

@[simp] lemma front_zero (i : Fin n) (τ : Perm (Fin n)) : front i τ 0 = i.succ := by
  simp [front]

lemma front_succ (i l : Fin n) (τ : Perm (Fin n)) :
    front i τ l.succ = if τ l = i then 0 else (τ l).succ := by
  by_cases he : τ l = i
  · simp [front,he]
  simp [front,he,swap_apply_of_ne_of_ne]

lemma lower_front {S : Finset (Fin (n+1))} (hS : 0 ∈ S) (i : Fin n) (τ : Perm (Fin n)) :
    lower (insert 0 (S.image (front i τ))) = insert i ((lower S).image τ) := by
  ext l
  simp only [lower_mem,mem_insert,Fin.succ_ne_zero,false_or,mem_image]
  constructor
  · rintro ⟨x,hx,he⟩
    cases x using Fin.cases with
    | zero => left; simpa using he.symm
    | succ x =>
      rw [front_succ] at he
      split at he
      · exact (Fin.succ_ne_zero l he.symm).elim
      exact Or.inr ⟨x,hx,Fin.succ_injective _ he⟩
  · rintro (rfl|⟨x,hx,rfl⟩)
    · exact ⟨0,hS,front_zero _ _⟩
    by_cases he : τ x = i
    · exact ⟨0,hS,by rw [front_zero,he]⟩
    exact ⟨x.succ,hx,by simp [front_succ,he]⟩

lemma lower_trail (i : Fin n) (τ : Perm (Fin n)) (k : ℕ) :
    lower (trail (front i τ) 0 (k+1)) = trail τ i k := by
  induction k with
  | zero => rw [trail_succ,trail_empty,trail_empty];exact lower_one
  | succ k ih =>
    have hz : 0 ∈ trail (front i τ) 0 (k+1) := by rw [trail_succ];simp
    rw [trail_forward,lower_front hz,ih,trail_forward]

lemma lower_card {S : Finset (Fin (n+1))} (hS : 0 ∈ S) :
    S.card = (lower S).card + 1 := by
  have he : S = insert 0 ((lower S).image Fin.succ) := by
    ext i
    cases i using Fin.cases
    · simp [hS]
    · simp
  have hm := congrArg Finset.card he
  rwa [card_insert_of_notMem (by simp),card_image_of_injective _ (Fin.succ_injective _)] at hm

lemma fee_front (i : Fin n) (τ : Perm (Fin n)) (k : ℕ) :
    fee (front i τ) (k+1) 0 = fee τ k i := by
  have hz : 0 ∈ trail (front i τ) 0 (k+1) := by rw [trail_succ];simp
  simp only [fee,fullTrail,lower_card hz,lower_trail,Nat.add_right_cancel_iff]

end Bulk.Reef
