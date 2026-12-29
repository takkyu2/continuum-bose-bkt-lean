module

public import Mathlib

/-! # Quadratic estimates for sums over finite sets -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



open scoped BigOperators

variable {α β : Type*} {s : Finset α} {t : Finset β} {f : α → ℝ}

lemma sum_sq (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, f i^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

lemma expect_sq (hs : s.Nonempty) (f : α → ℝ) :
    (𝔼 i ∈ s, f i)^2 ≤ 𝔼 i ∈ s, (f i)^2 := by
  have hh : (0:ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  rw [Finset.expect_eq_sum_div_card,Finset.expect_eq_sum_div_card,div_pow]
  field_simp
  simpa [mul_comm] using sum_sq s f

lemma expect_close (hs : s.Nonempty) {x y : ℝ}
    (h : ∀ a ∈ s, (f a - x)^2 ≤ y) : ((𝔼 a ∈ s, f a) - x)^2 ≤ y := by
  rw [← Finset.expect_const hs x,← Finset.expect_sub_distrib]
  exact (expect_sq hs _).trans (Finset.expect_le hs h)

lemma sq_sub_comm (x y : ℝ) : (x-y)^2 = (y-x)^2 := by ring

lemma expect_gap (hs : s.Nonempty) (ht : t.Nonempty) {g : β → ℝ} {c : ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ t, (f i - g j)^2 ≤ c) :
    ((𝔼 i ∈ s, f i) - 𝔼 j ∈ t, g j)^2 ≤ c := by
  refine expect_close hs (fun i hi => ?_)
  rw [sq_sub_comm]
  exact expect_close ht fun j hj => by rw [sq_sub_comm]; exact h i hi j hj

lemma two_expect_sq (hs : s.Nonempty) (ht : t.Nonempty) (f : α → β → ℝ) :
    (𝔼 i ∈ s, 𝔼 j ∈ t, f i j)^2 ≤ 𝔼 i ∈ s, 𝔼 j ∈ t, (f i j)^2 :=
  (expect_sq hs _).trans (Finset.expect_le_expect fun _ _ => expect_sq ht _)

lemma two_expect_sub (s : Finset α) (t : Finset β) (f g : α → β → ℝ) :
    (𝔼 i ∈ s, 𝔼 j ∈ t, f i j) - (𝔼 i ∈ s, 𝔼 j ∈ t, g i j) =
      𝔼 i ∈ s, 𝔼 j ∈ t, (f i j - g i j) := by simp [Finset.expect_sub_distrib]

lemma six_step {a b c d e f g : ℝ} :
    (a-g)^2 ≤ 6 * ((a-b)^2 + (b-c)^2 + (c-d)^2 + (d-e)^2 + (e-f)^2 + (f-g)^2) := by
  have h := sum_sq Finset.univ (![a-b,b-c,c-d,d-e,e-f,f-g] : Fin 6 → ℝ)
  simp [Fin.sum_univ_succ] at h
  linarith

lemma three_step (a b c d : ℝ) :
    (a-d)^2 ≤ 3 * ((a-b)^2 + (b-c)^2 + (c-d)^2) := by
  nlinarith [sq_nonneg (a-2*b+c),sq_nonneg (b-2*c+d),sq_nonneg (a-b-c+d)]

lemma two_step (a b c : ℝ) : (a-c)^2 ≤ 2 * ((a-b)^2 + (b-c)^2) := by
  nlinarith [sq_nonneg (a-2*b+c)]

end Bulk.Block
