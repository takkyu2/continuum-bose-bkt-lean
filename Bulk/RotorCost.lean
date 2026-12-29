module

public import Bulk.RotorLinear
public import Bulk.BatchLoss

/-! # Tests for winding profiles with information invariant under relabeling -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift Batch
open scoped ENNReal

variable {X : Type} [MeasureSpace X] {R : X → X → Prop} {d s o : X → ℝ}
    {z : Space} {u n m : ℕ} {p q H A : ℝ} {F : X → ℝ → ℝ} {f g : ℝ → ℝ}

structure Cost (z : Space) (u : ℕ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ t, 0 ≤ f t
  cap : ∃ H : ℝ, 0 ≤ H ∧ ∀ t, f t ≤ H
  floor : ∀ t, 1 ≤ fan z u f t

structure Short (z : Space) (u : ℕ) (f : ℝ → ℝ) : Prop extends Cost z u f where
  zero : f 0 = 0
  fin : (Set.range f).Finite

structure Family (z : Space) (u : ℕ) (R : X → X → Prop) (d : X → ℝ) (F : X → ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry F)
  still : Still R F
  nn : ∀ x t, 0 ≤ F x t
  cap : ∃ H : ℝ, 0 ≤ H ∧ ∀ x t, F x t ≤ H
  floor : ∀ x, d x ≠ 0 → ∀ t, 1 ≤ fan z u (F x) t

def Pass (z : Space) (u : ℕ) (R : X → X → Prop) (d s : X → ℝ) (p : ℝ) : Prop :=
  ∀ F, Family z u R d F → p * (∫ x, d x) ≤ ∫ x, d x * F x (s x)

lemma Cost.shift (hf : Cost z u f) {o : X → ℝ} (ho : Measurable o) (hi : Still R o) (d : X → ℝ) :
    Family z u R d (fun x t => f (t-o x)) := by
  obtain ⟨H,hH,h⟩ := hf.cap
  refine ⟨hf.meas.comp (measurable_snd.sub (ho.comp measurable_fst)),
    fun x y he => by simp only [hi x y he],fun _ _ => hf.nn _,⟨H,hH,fun _ _ => h _⟩,?_⟩
  intro x _ t
  simp only [sub_eq_add_neg,fan_translate]
  exact hf.floor _

lemma integrable_product (hd : Weight d) (hf : Measurable s)
    (hn : ∀ x, 0 ≤ s x) (hc : ∀ x, s x ≤ H) : Integrable (fun x => d x * s x) := by
  refine (hd.int.mul_const H).mono' (hd.meas.mul hf).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hd.nn _) (hn _))]
  exact mul_le_mul_of_nonneg_left (hc x) (hd.nn _)

lemma Family.int (hF : Family z u R d F) (hd : Weight d) (hs : Measurable s) :
    Integrable (fun x => d x * F x (s x)) := by
  obtain ⟨_,_,hh⟩ := hF.cap
  exact integrable_product hd (s:=fun x => F x (s x))
    (hF.meas.comp (measurable_id.prodMk hs)) (fun _ => hF.nn _ _) (fun _ => hh _ _)

end Bulk.Roll
