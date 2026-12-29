module

public import Mathlib

/-! # Bounded measurable functions used for the finite volume integrations -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

variable {S X : Type} [MeasurableSpace S] [MeasurableSpace X] {f g : S → ℝ}

structure Nice (f : S → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ C, ∀ x, |f x| ≤ C

namespace Nice

lemma const (c : ℝ) : Nice (fun _ : S => c) :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma of_nn {C : ℝ} (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ C) :
    Nice f := ⟨hm,C,fun x => by rw [abs_of_nonneg (hn x)]; exact hu x⟩

lemma upper (h : Nice f) : ∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨|C|,abs_nonneg _,fun x => (hC x).trans (le_abs_self _)⟩

lemma comp (hf : Nice f) {Y : X → S} (h : Measurable Y) :
    Nice (fun x => f (Y x)) := by
  obtain ⟨C,hC⟩ := hf.bound
  exact ⟨hf.meas.comp h,C,fun x => hC _⟩

lemma mul (hf : Nice f) (hg : Nice g) : Nice (fun x => f x * g x) := by
  obtain ⟨C,hc,hu⟩ := hf.upper
  obtain ⟨D,_,hv⟩ := hg.upper
  exact ⟨hf.meas.mul hg.meas,C*D,fun x => by
    rw [abs_mul]; exact mul_le_mul (hu x) (hv x) (abs_nonneg _) hc⟩

lemma add (hf : Nice f) (hg : Nice g) : Nice (fun x => f x + g x) := by
  obtain ⟨C,hc⟩ := hf.bound
  obtain ⟨D,hd⟩ := hg.bound
  exact ⟨hf.meas.add hg.meas,C+D,fun x => (abs_add_le _ _).trans (add_le_add (hc x) (hd x))⟩

lemma neg (hf : Nice f) : Nice (fun x => -f x) := by
  obtain ⟨C,hc⟩ := hf.bound
  exact ⟨hf.meas.neg,C,fun x => by rw [abs_neg]; exact hc x⟩

lemma sub (hf : Nice f) (hg : Nice g) : Nice (fun x => f x - g x) := hf.add hg.neg

lemma exp (hf : Nice f) : Nice (fun x => Real.exp (f x)) := by
  obtain ⟨C,hc⟩ := hf.bound
  exact of_nn hf.meas.exp (fun x => (Real.exp_pos _).le) (C:=Real.exp C)
    (fun x => Real.exp_le_exp.mpr ((le_abs_self _).trans (hc x)))

lemma sum {ι : Type} (s : Finset ι) {F : ι → S → ℝ} (h : ∀ i ∈ s, Nice (F i)) :
    Nice (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (S:=S) 0)
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma prod {ι : Type} (s : Finset ι) {F : ι → S → ℝ} (h : ∀ i ∈ s, Nice (F i)) :
    Nice (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (S:=S) 1)
  | @insert i s hi ih =>
    simp_rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma int (hf : Nice f) (μ : Measure S) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C,hC⟩ := hf.bound
  exact Integrable.of_bound hf.meas.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

lemma marginal (ν : Measure X) [IsProbabilityMeasure ν] {F : S → X → ℝ}
    (hf : Nice (Function.uncurry F)) :
    Nice (fun s => ∫ x, F s x ∂ν) := by
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨(hf.meas.stronglyMeasurable.integral_prod_right (ν:=ν)).measurable,C,fun s => ?_⟩
  have hi : Nice (F s) := hf.comp (measurable_const.prodMk measurable_id)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa using integral_mono (hi.int ν).norm (integrable_const C)
    (show (fun x => ‖F s x‖) ≤ fun _ => C from fun x => by
      change ‖F s x‖ ≤ C; rw [Real.norm_eq_abs]; exact hC (s,x))

end Nice
end Bulk.Ribbon
