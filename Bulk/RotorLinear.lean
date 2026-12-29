module

public import Bulk.RotorFan

/-! # Order and translation properties of the binary averages -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Finset Classical RelayShift

variable {z : Space} {a c : ℝ} {m n : ℕ} {f g : ℝ → ℝ}

lemma flip_floor (h : ∀ x, c ≤ f x) (a : ℝ) : ∀ x, c ≤ flipAvg a f x := by
  intro x
  unfold flipAvg
  linarith only [h x,h (x+a)]

lemma fan_floor (h : ∀ x, c ≤ f x) (z : Space) (n : ℕ) : ∀ x, c ≤ fan z n f x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [add_comm n 1,fan_add]
    exact flip_floor (flip_floor (flip_floor ih (z 0)) (z 1)) (z 2)

lemma flip_div (a c : ℝ) (f : ℝ → ℝ) :
    flipAvg a (fun x => f x / c) = fun x => flipAvg a f x / c := by
  ext x;unfold flipAvg;ring

lemma fan_div (z : Space) (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    fan z n (fun x => f x / c) = fun x => fan z n f x / c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [add_comm n 1,fan_add,fan_add,ih]
    simp only [show fan z 1 = step z from rfl,step,Function.comp_apply,flip_div]

lemma flip_translate (a c : ℝ) (f : ℝ → ℝ) :
    flipAvg a (fun x => f (x+c)) = fun x => flipAvg a f (x+c) := by
  ext x;simp only [flipAvg];rw [add_right_comm x a c]

lemma fan_translate (z : Space) (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    fan z n (fun x => f (x+c)) = fun x => fan z n f (x+c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [add_comm n 1,fan_add,fan_add,ih]
    simp only [show fan z 1 = step z from rfl,step,Function.comp_apply,flip_translate]

lemma fan_mono (hf : ∀ x, f x ≤ g x) (z : Space) (n : ℕ) : ∀ x, fan z n f x ≤ fan z n g x := by
  have h {u v : ℝ → ℝ} (h : ∀ x, u x ≤ v x) (a : ℝ) (x : ℝ) :
      flipAvg a u x ≤ flipAvg a v x :=
    div_le_div_of_nonneg_right (add_le_add (h x) (h (x+a))) (by norm_num)
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [add_comm n 1,fan_add,fan_add]
    exact h (h (h ih (z 0)) (z 1)) (z 2)

end Bulk.Roll
