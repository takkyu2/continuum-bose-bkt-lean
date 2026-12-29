module

public import Bulk.RotorCost

/-! # Composition of observations and smoothing -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift Batch
open scoped ENNReal

variable {X : Type} [MeasureSpace X] {R : X → X → Prop} {d s o : X → ℝ}
    {z : Space} {u n m : ℕ} {p q H A : ℝ} {F : X → ℝ → ℝ} {f g : ℝ → ℝ}

structure Bounded (H : ℝ) (F : X → ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry F)
  nn : ∀ x t, 0 ≤ F x t
  le : ∀ x t, F x t ≤ H

lemma Bounded.flip (h : Bounded H F) (a : ℝ) :
    Bounded H (fun x => flipAvg a (F x)) := by
  have hs : Measurable (fun t : X × ℝ => (t.1,t.2+a)) :=
    measurable_fst.prodMk (measurable_snd.add_const _)
  refine ⟨(h.meas.add (h.meas.comp hs)).div_const 2,fun x => flip_nn (h.nn x) a,?_⟩
  intro x t
  unfold flipAvg
  linarith only [h.le x t,h.le x (t+a)]

lemma Bounded.fan (h : Bounded H F) (z : Space) (n : ℕ) :
    Bounded H (fun x => Roll.fan z n (F x)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [add_comm n 1,fan_add]
    exact ((ih.flip (z 0)).flip (z 1)).flip (z 2)

lemma Bounded.along (h : Bounded H F) (hs : Measurable s) :
    Measurable (fun x => F x (s x)) :=
  h.meas.comp (measurable_id.prodMk hs)

lemma Bounded.int (h : Bounded H F) (hd : Weight d) (hs : Measurable s) :
    Integrable (fun x => d x * F x (s x)) :=
  integrable_product hd (s:=fun x => F x (s x)) (h.along hs) (fun _ => h.nn _ _) (fun _ => h.le _ _)

lemma Bounded.translate (h : Bounded H F) (hs : Measurable s) :
    Bounded H (fun x t => F x (t + s x)) :=
  ⟨h.meas.comp (measurable_fst.prodMk (measurable_snd.add (hs.comp measurable_fst))),
    fun _ _ => h.nn _ _, fun _ _ => h.le _ _⟩

end Bulk.Roll
