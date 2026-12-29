module

public import Bulk.ShiftPeak

/-! # Translation averages and the binomial expansion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open Finset Classical
variable {E : Type} [AddCommMonoid E]

lemma flip_expansion (r : E) (n : ℕ) (f : E → ℝ) (x : E) :
    (flipAvg r)^[n] f x = ∑ i ∈ range (n+1), coin n i * f (x+i • r) := by
  induction n generalizing x with
  | zero => simp [coin]
  | succ n ih =>
    rw [Function.iterate_succ_apply',flipAvg]
    rw [ih x,ih (x+r),sum_range_succ' _ n,sum_range_succ _ n,
      sum_range_succ _ (n+1),sum_range_succ' _ n]
    simp only [coin,Nat.choose_zero_right,Nat.choose_self,Nat.cast_one,
      zero_smul,add_zero,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
    have he (i : ℕ) : x+r + i • r = x + (i+1) • r := by rw [succ_nsmul];ac_rfl
    simp_rw [he]
    rw [add_add_add_comm,add_div,← sum_add_distrib,sum_div]
    conv_rhs => rw [add_assoc]
    congr 1
    · apply sum_congr rfl
      intro i hi
      ring
    · ring

end Bulk.RelayShift
