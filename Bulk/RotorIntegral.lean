module

public import Bulk.RotorSmooth

/-! # Averaging commutes with integration against a finite density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift Batch
open scoped ENNReal

variable {X : Type} [MeasureSpace X] {R : X → X → Prop} {d s o : X → ℝ}
    {z : Space} {u n m : ℕ} {p q H A : ℝ} {F : X → ℝ → ℝ} {f g : ℝ → ℝ}

def curve (d : X → ℝ) (F : X → ℝ → ℝ) (t : ℝ) := ∫ x, d x * F x t

lemma curve_flip (hd : Weight d) (h : Bounded H F) (a : ℝ) :
    flipAvg a (curve d F) = curve d (fun x => flipAvg a (F x)) := by
  ext t
  simp only [curve,flipAvg,← mul_div_assoc,mul_add]
  rw [integral_div,integral_add (h.int hd (s:=fun _ => t) measurable_const)
    (h.int hd (s:=fun _ => t+a) measurable_const)]

lemma curve_fan (hd : Weight d) (h : Bounded H F) (z : Space) (n : ℕ) :
    fan z n (curve d F) = curve d (fun x => fan z n (F x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [add_comm n 1,fan_add,ih]
    have ha := h.fan z n
    simp only [fan_add,show fan z 1 = step z from rfl,step,Function.comp_apply]
    rw [curve_flip hd ha,curve_flip hd (ha.flip (z 0)),
      curve_flip hd ((ha.flip (z 0)).flip (z 1))]

lemma curve_nn (hd : Weight d) (h : Bounded H F) (t : ℝ) :
    0 ≤ curve d F t :=
  integral_nonneg fun x => mul_nonneg (hd.nn x) (h.nn x t)

lemma curve_cap (hd : Weight d) (h : Bounded H F) (t : ℝ) :
    curve d F t ≤ H * ∫ x, d x := by
  rw [← integral_const_mul]
  exact integral_mono (h.int hd (s:=fun _ => t) measurable_const) (hd.int.const_mul _) fun x =>
    (mul_le_mul_of_nonneg_left (h.le x t) (hd.nn _)).trans_eq (mul_comm _ _)

end Bulk.Roll
