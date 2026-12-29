module

public import Bulk.DeckFrame
public import Bulk.DeckFactor

/-! # Summing the exterior permutation with both endpoint lists fixed -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Deck
open Finset Wire Sail Classical
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m k r s t j : ℕ}
    {π τ : Perm ι} {i l : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}
variable {e : Map (Fin n) k r} {ρ : Perm (Fin n)} {a' : Fin k ↪ Fin (k+1)} {z' : Fin (k+1)}
    {hn : n = r*(k+1)+m}

lemma remainder {A B : Type} [Fintype B] {σ : Perm (A ⊕ B)}
    (h : ∀ x, σ (.inl x) = .inl x) :
    ∃ τ : Perm B, σ = Perm.sumCongr (1 : Perm A) τ := by
  have hr (y : B) : ∃ z : B, σ (.inr y) = .inr z := by
    cases he : σ (.inr y) with
    | inl x => cases σ.injective (he.trans (h x).symm)
    | inr z => exact ⟨z,rfl⟩
  choose f hf using hr
  have hi : Function.Injective f := by
    intro x y he
    exact Sum.inr.inj (σ.injective (by rw [hf,hf,he]))
  refine ⟨Equiv.ofBijective f hi.bijective_of_finite,Equiv.ext fun x => ?_⟩
  cases x with
  | inl x => exact h x
  | inr y => exact hf y

def join (e : Map (Fin n) k r) (hn : n = r*(k+1)+m) (σ : Perm (Back r m)) : Perm (Fin n) :=
  ((source e hn).symm.trans (Perm.sumCongr (1 : Perm (Front k r)) σ)).trans (sink e hn)

lemma join_left (σ : Perm (Back r m)) (x : Front k r) :
    join e hn σ (source e hn (.inl x)) = sink e hn (.inl x) := by
  simp [join]

lemma join_right (σ : Perm (Back r m)) (y : Back r m) :
    join e hn σ (source e hn (.inr y)) = sink e hn (.inr (σ y)) := by
  simp [join]

lemma exists_join (h : Follows e ρ) (hn : n = r*(k+1)+m) :
    ∃ σ : Perm (Back r m), ρ = join e hn σ := by
  obtain ⟨σ,hσ⟩ := remainder (next_free h hn)
  refine ⟨σ,next_inj e hn ?_⟩
  rw [hσ]
  apply Equiv.ext
  intro z
  simp [induced,join]

lemma sum_follows (e : Map (Fin n) k r) (hn : n = r*(k+1)+m)
    (g : Perm (Fin n) → ℝ≥0∞) :
    ∑ ρ, flag (Follows e ρ)*g ρ ≤ ∑ σ, g (join e hn σ) := by
  have he (σ : Perm (Back r m)) :
      g (join e hn σ) = ∑ ρ, if ρ = join e hn σ then g ρ else 0 := by simp
  apply le_trans _ (le_of_eq (sum_congr rfl (fun σ _ => (he σ).symm)))
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun ρ _ => ?_
  unfold flag
  split
  · rename_i h
    obtain ⟨σ,hs⟩ := exists_join h hn
    refine le_trans ?_ (single_le_sum
      (f:=fun τ => if ρ = join e hn τ then g ρ else 0) (fun _ _ => zero_le) (mem_univ σ))
    rw [one_mul,ite_eq_left hs]
  simp

end Bulk.Deck
