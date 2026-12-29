module

public import Bulk.ShiftCenter
public import Bulk.ShiftCode

/-! # Separate countably many test profiles by invariant real translations -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Finset Classical RelayShift

variable {z : Space} {a c : ℝ} {m n : ℕ} {f g : ℝ → ℝ}

abbrev Wind := Fin 3 → ℤ

lemma code_zero (z : Space) : code z 0 = 0 := by simp [RelayShift.code]

lemma code_sub (z : Space) (u v : Wind) : code z (u-v) = code z u - code z v := by
  simp [RelayShift.code,mul_sub,sum_sub_distrib]

lemma code_axis (z : Space) (i : Fin 3) : code z (Pi.single i 1) = z i := by
  simp [RelayShift.code,Pi.single_apply]

lemma nonzero_axis (hz : Function.Injective (code z)) (i : Fin 3) : z i ≠ 0 := by
  intro h
  have he := hz ((code_axis z i).trans (h.trans (code_zero z).symm))
  have hi := congrFun he i
  simp at hi

structure Tags (z : Space) (J : Type) where
  val : J → ℝ
  apart : ∀ i j : J, ∀ u : Wind, val i = val j + code z u → i = j
  off : ∀ i : J, ∀ u : Wind, val i + code z u ≠ 0

lemma tags_exist (z : Space) (J : Type) [Countable J] : Nonempty (Tags z J) := by
  obtain ⟨e,he⟩ := exists_injective_nat J
  let S := Set.range (fun p : ℤ × Wind => code z p.2 / p.1)
  obtain ⟨b,hb⟩ := show ∃ b : ℝ, b ∉ S from by
    by_contra! hf
    have hc : S.Countable := Set.countable_range _
    rw [Set.eq_univ_of_forall hf] at hc
    exact Set.not_countable_univ hc
  have h (i : ℤ) (hi : (i:ℝ) ≠ 0) (u : Wind) : b * i ≠ code z u := by
    exact fun hu => hb ⟨(i,u),(div_eq_iff hi).mpr hu.symm⟩
  refine ⟨fun i => b*(↑(e i)+1),?_,?_⟩
  · intro i j u hh
    apply he
    by_contra hn
    have h1 : (↑((e i:ℤ)-e j):ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (by exact_mod_cast hn : (e i:ℤ) ≠ e j)
    apply h _ h1 u
    push_cast
    linarith only [hh]
  · intro i u hh
    have h1 : (↑(-((e i:ℤ)+1)):ℝ) ≠ 0 := by push_cast; exact neg_ne_zero.mpr (by positivity)
    apply h _ h1 u
    push_cast
    linarith only [hh]

end Bulk.Roll
