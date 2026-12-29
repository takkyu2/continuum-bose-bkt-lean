module

public import Bulk.ShiftMany

/-! # Two lower bounds on the payoffs force a positive share of the better one -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open Finset Classical
variable {X E : Type} [Fintype X] [Nonempty X] [AddCommMonoid E]
  {a b c : ℝ} {r : E} {g : X → E} {f : E → ℝ}

def avg {X : Type} [Fintype X] (F : X → ℝ) := (∑ i, F i) / Fintype.card X

lemma le_avg (F : X → ℝ) (h : ∀ i, c ≤ F i) : c ≤ avg F := by
  have hp : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [avg,le_div_iff₀ hp,mul_comm]
  simpa using (sum_le_sum (s:=univ) fun i _ => h i)

def Pairs {X E : Type} [Fintype X] [AddCommMonoid E] (g : X → E) (r : E) :=
  ∀ A : Finset X, Fintype.card X ≤ A.card + Fintype.card X/64 →
    ∃ i ∈ A, ∃ j ∈ A, g j = g i + r

lemma Pairs.share (h : Pairs g r) (F : X → ℝ) (hab : a ≤ b)
    (h₁ : ∀ i, a ≤ F i) (h₂ : ∀ i j, g j = g i + r → b ≤ (F i + F j)/2) :
    a + (b-a)/64 ≤ avg F := by
  let S := univ.filter fun i => F i < b
  have hs : ¬ Fintype.card X ≤ S.card + Fintype.card X/64 := by
    intro hh
    obtain ⟨i,hi,j,hj,he⟩ := h S hh
    linarith only [(mem_filter.mp hi).2,(mem_filter.mp hj).2,h₂ i j he]
  have hle : Fintype.card X ≤ (64:ℝ) * Sᶜ.card := by
    exact_mod_cast (show Fintype.card X ≤ 64 * Sᶜ.card by rw [card_compl];omega)
  have hg : (S.card:ℝ)*a + Sᶜ.card*b ≤ ∑ i, F i := by
    rw [← sum_add_sum_compl S]
    refine add_le_add (by simpa using sum_le_sum (s:=S) fun i _ => h₁ i) ?_
    have h' (i) (hi : i ∈ Sᶜ) : b ≤ F i :=
      le_of_not_gt fun he => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,he⟩)
    simpa using sum_le_sum h'
  have hc : (S.card:ℝ) + Sᶜ.card = Fintype.card X := by exact_mod_cast S.card_add_card_compl
  rw [avg,le_div_iff₀ (by exact_mod_cast (Fintype.card_pos (α:=X)))]
  linarith only [hg,mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hab),congrArg (· * a) hc]

def flipAvg (r : E) (f : E → ℝ) (x : E) := (f x + f (x+r))/2

lemma flip_nn (hf : ∀ x, 0 ≤ f x) (r x : E) : 0 ≤ flipAvg r f x :=
  div_nonneg (add_nonneg (hf x) (hf (x+r))) (by norm_num)

end Bulk.RelayShift
