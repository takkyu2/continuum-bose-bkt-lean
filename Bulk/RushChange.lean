module

public import Bulk.RushRank

/-! # Restriction, relabeling and insertion for spatial packing -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rush
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Filter Topology Lagoon Current Pond Cane
open scoped ENNReal Nat
open Classical
variable {L T t s a b h c d ε R A K : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {i : Fin n} {O : Fin m → Space}
    {S : Finset (Fin n)}

lemma embed {Q : Vec Space k} (σ : Fin n → Fin k)
    (hq : ∀ i, Q (σ i) = P i) (h : Clear L R b o P S) : Clear L R b o Q (S.image σ) := by
  intro i hi
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
  rw [hq]
  refine ⟨(h l hl).1,?_⟩
  intro j hj hne
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
  rw [hq]
  exact (h l hl).2 r hr (fun e => hne (congrArg σ e))

lemma rank_map {Q : Vec Space k} (σ : Fin n → Fin k) (hs : Function.Injective σ)
    (hq : ∀ i, Q (σ i) = P i) (L R b : ℝ) (o : Space) :
    rank L R b o P ≤ rank L R b o Q := by
  obtain ⟨S,hS,he⟩ := attain L R b o P
  rw [← he,← card_image_of_injective S hs]
  exact rank_ge (embed σ hq hS)

lemma rank_perm (L R b : ℝ) (o : Space) (P : Vec Space n) (σ : Perm (Fin n)) :
    rank L R b o (P ∘ σ) = rank L R b o P :=
  le_antisymm (rank_map σ σ.injective (fun _ => rfl) _ _ _ _)
    (rank_map σ.symm σ.symm.injective (by simp) _ _ _ _)

lemma remove {S' : Finset (Fin (n+1))} (h : Clear L R b o (put p P) (n:=n+1) S') :
    Clear L R b o P (Reef.lower S') := by
  intro i hi
  have hh := h i.succ ((Reef.lower_mem S' i).mp hi)
  simp only [put_succ] at hh
  refine ⟨hh.1,?_⟩
  intro j hj he
  simpa using hh.2 j.succ ((Reef.lower_mem S' j).mp hj)
    (fun e => he (Fin.succ_injective _ e))

lemma rank_put (L R b : ℝ) (o p : Space) (P : Vec Space n) :
    rank L R b o P ≤ rank L R b o (put p P) ∧
    rank L R b o (put p P) ≤ rank L R b o P + (if Inside L (2*R) o p then 1 else 0) := by
  refine ⟨rank_map Fin.succ (Fin.succ_injective n) (fun _ => put_succ _ _ _) _ _ _ _,?_⟩
  obtain ⟨S,hS,he⟩ := attain L R b o (put p P)
  have hr := rank_ge (remove hS)
  rw [← he]
  by_cases hz : 0 ∈ S
  · have hp := (hS 0 hz).1
    rw [put_zero] at hp
    rw [if_pos hp,Reef.lower_card hz,Nat.cast_add,Nat.cast_one]
    exact add_le_add hr le_rfl
  have he' : S = (Reef.lower S).image Fin.succ := by
    ext i;cases i using Fin.cases <;> simp [hz]
  have hc := congrArg Finset.card he'
  rw [card_image_of_injective _ (Fin.succ_injective _)] at hc
  rw [hc];split <;> linarith

end Bulk.Rush
