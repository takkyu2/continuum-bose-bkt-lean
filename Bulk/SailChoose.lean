module

public import Bulk.SailBound

/-! # Distinct separated candidates at the two ends of selected segments -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sail
open Finset Wire Classical
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m k r s t : ℕ}
    {π τ σ : Perm ι} {i l j : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}

open Shoal Tide Cove
variable {L R : ℝ} {O : Fin m → Space} {P : Vec Space n} {ρ : Perm (Fin n)}

def Many (L R b x : ℝ) (O : Fin m → Space) (P : Vec Space n) (D : Finset (Fin n)) :=
  ∃ S : Finset (Fin n), S ⊆ D ∧ x ≤ S.card ∧ ∀ i ∈ S, (∃ j, Inside L (2*R) (O j) (P i)) ∧
    ∀ l ∈ S, i ≠ l → b ≤ torusNorm L (P l-P i)

def Failure (L R b x : ℝ) (O : Fin m → Space) (k : ℕ)
    (ρ : Perm (Fin n)) (P : Vec Space n) (U : Finset (Fin n)) :=
  ¬ Many L R b x O P (starts ρ k U) ∨ ¬ Many L R b x O P (arrivals ρ k U)

lemma fails {S : Finset (Fin n)} (hs : ∀ i ∈ S, k < (orbit ρ i).card ∧
    (∃ j, Inside L (2*R) (O j) (P i)) ∧ ∀ l ∈ S, i ≠ l → b ≤ torusNorm L (P l-P i))
    (D : Finset (Fin n)) (h : ¬Many L R b x O P D) :
    ((S ∩ D).card:ℝ) < x := by
  refine lt_of_not_ge fun he => h ⟨S ∩ D,inter_subset_right,he,?_⟩
  intro i hi
  have hi' := hs i (mem_inter.mp hi).1
  exact ⟨hi'.2.1,fun l hl => hi'.2.2 l (mem_inter.mp hl).1⟩

lemma choose_endpoints (h : Plenty L R b x O k ρ P)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hk : k*α ≤ 1/2) (y : ℝ) :
    chance (markWeight α) (Failure L R b y O k ρ P) ≤ 2*Real.exp (y-x*α/4) := by
  obtain ⟨S,hS,hs⟩ := h
  have hl := fun i hi => (hs i hi).1
  have hc := Real.exp_le_exp.mpr (show y-S.card*α/4 ≤ y-x*α/4 by
    linarith [mul_le_mul_of_nonneg_right hS ha])
  rw [two_mul]
  refine le_trans ((law ha ha').either ?_)
    (add_le_add ((tail hl ha ha' hk y).trans hc) ((tail_end hl ha ha' hk y).trans hc))
  intro U h
  exact h.imp (fails hs _) (fails hs _)

lemma stable {U : Finset (Fin n)} {σ : Perm (Fin n)}
    (h : Fixed σ (starts ρ k U)) (hk : 0 < k) :
    Failure L R b x O k (ρ*σ) P U ↔ Failure L R b x O k ρ P U := by
  rw [Failure,Failure,unchanged h,arrival_stable h hk]

end Bulk.Sail
