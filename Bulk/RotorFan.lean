module

public import Bulk.ShiftBox

/-! # A product of three independent binomial averages -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Finset Classical RelayShift

variable {z : Space} {a c : ℝ} {m n : ℕ} {f g : ℝ → ℝ}

def step (z : Space) := flipAvg (z 2) ∘ flipAvg (z 1) ∘ flipAvg (z 0)

def fan (z : Space) (n : ℕ) := (step z)^[n]

lemma fan_zero (z : Space) (f : ℝ → ℝ) : fan z 0 f = f := rfl

lemma fan_add (z : Space) (m n : ℕ) (f : ℝ → ℝ) :
    fan z (m+n) f = fan z m (fan z n f) := Function.iterate_add_apply _ _ _ _

lemma flip_comm (a b : ℝ) :
    Function.Commute (flipAvg a) (flipAvg b) := by
  intro F
  ext x
  unfold flipAvg
  rw [add_right_comm x a b]
  ring

lemma fan_prod (z : Space) (n : ℕ) (f : ℝ → ℝ) :
    fan z n f = (flipAvg (z 2))^[n] ((flipAvg (z 1))^[n] ((flipAvg (z 0))^[n] f)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fan,Function.iterate_succ_apply']
    change step z (fan z n f) = _
    rw [ih]
    simp only [step,Function.comp_apply,Function.iterate_succ_apply']
    rw [((flip_comm (z 0) (z 2)).iterate_right n) _,
      ((flip_comm (z 0) (z 1)).iterate_right n) _,
      ((flip_comm (z 1) (z 2)).iterate_right n) _]

lemma fan_box (z : Space) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    fan z n f x = box n (fun i j k => f (atIndex z x i j k)) := by
  simp only [fan_prod,flip_expansion,RelayShift.box,atIndex,nsmul_eq_mul]

end Bulk.Roll
