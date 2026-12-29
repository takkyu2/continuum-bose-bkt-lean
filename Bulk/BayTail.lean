module

public import Bulk.BayBound

/-! # Removing the first marked time of a killed bridge -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}

def fade (h : ℝ) (F : Tests j) (w : Fin (j+1) → Space) :=
  ENNReal.ofReal (Real.exp (-h * ∑ i : Fin j, (F i (w i.succ)).toReal))

lemma fade_meas (h : ℝ) {F : Tests j} (hF : ∀ i, Measurable (F i)) :
    Measurable (fade h F) := by
  unfold fade
  apply Measurable.ennreal_ofReal
  apply Real.measurable_exp.comp
  apply Measurable.const_mul
  exact Finset.measurable_sum _ fun i _ =>
    ((hF i).comp (measurable_pi_apply i.succ)).ennreal_toReal

def shiftTest (F : Tests (j+1)) : Tests j := fun i => F i.succ

variable {G : Tests (j+1)}

lemma bill_cons (hh : 0 < h) (hG : ∀ i, Measurable (G i)) (p q y : Space) :
    armIntegral h y q (fun w : Fin (j+1) → Space => bill G (Fin.cons p w)) =
      G 0 y * walk (duration h j) y q + armIntegral h y q (bill (shiftTest G)) := by
  have he (w : Fin (j+1) → Space) :
      bill G (Fin.cons p w) = G 0 (w 0) + bill (shiftTest G) w := by
    simp [bill,Fin.sum_univ_succ,shiftTest]
  simp_rw [he]
  rw [arm_add (f:=fun w => G 0 (w 0)) (g:=bill (shiftTest G)) h y q ((hG 0).comp (measurable_pi_apply 0))
    (bill_meas (fun i => hG i.succ)),arm_start hh y q (hG 0),mul_comm]
  rfl

lemma fade_cons (h : ℝ) (hG : ∀ i, Measurable (G i)) (p q y : Space) :
    armIntegral h y q (fun w : Fin (j+1) → Space => fade h G (Fin.cons p w)) =
      ENNReal.ofReal (Real.exp (-h * (G 0 y).toReal)) *
        armIntegral h y q (fade h (shiftTest G)) := by
  rw [arm_eq (f:=fun w : Fin (j+1) → Space => fade h G (Fin.cons p w)) h y q ((fade_meas h hG).comp (measurable_consPoint p _)),
    arm_eq h y q (fade_meas h (F:=shiftTest G) (fun i => hG i.succ)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun Q => ?_
  rw [mul_left_comm (ENNReal.ofReal _)]
  congr 1
  simp only [fade,Fin.sum_univ_succ,Fin.cons_succ,Fin.cons_zero,shiftTest,mul_add,Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

end Bulk.Bay
