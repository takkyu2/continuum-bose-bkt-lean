-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.RareArmsKey

/-! # Triangular change of measure for interacting legs

The test on a path may depend on all earlier paths, before their laws change.
The bound conditional on those paths is uniform. -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

open BoseGas2D.Gas

namespace Bulk.RareArms

open LoopBounds

theorem triangular {Y₁ Y₂ : Type*} [Nonempty Y₁] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {μ₁ : Measure Y₁} [SigmaFinite μ₁] {μ₂ : Measure Y₂} [SigmaFinite μ₂] {q : Y₁ → Y₂}
    (hq : Measurable q) {𝓔 : (Y₂ → ℝ≥0∞) → Prop} : ∀ {n : ℕ} {A : Fin n → (Fin n → Y₁) → Y₁ → ℝ≥0∞}
    {B : Fin n → Y₂ → ℝ≥0∞} (_ : ∀ i, Measurable (Function.uncurry (A i)))
    (_ : ∀ i W W', (∀ l, l < i → W l = W' l) → A i W = A i W') (_ : ∀ i, Measurable (B i))
    (_ : ∀ i W e, Measurable e → 𝓔 e → ∫⁻ z, A i W z * e (q z) ∂μ₁ ≤ ∫⁻ z, B i z * e z ∂μ₂)
    {H : (Fin n → Y₂) → ℝ≥0∞} (_ : Measurable H)
    (_ : ∀ i Z, 𝓔 fun z => H (Function.update Z i z)),
    ∫⁻ Z : Fin n → Y₁, (∏ i, A i Z (Z i)) * H (fun i => q (Z i)) ∂(Measure.pi fun _ => μ₁) ≤
      ∫⁻ Z : Fin n → Y₂, (∏ i, B i (Z i)) * H Z ∂(Measure.pi fun _ => μ₂)
  | 0, A, B, _, _, _, _, H, _, _ => by
    rw [Unfold.lintegral_pi_isEmpty _ _ Fin.elim0, Unfold.lintegral_pi_isEmpty _ _ Fin.elim0]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact le_of_eq (congrArg H (Subsingleton.elim _ _))
  | n + 1, A, B, hA, hp, hB, h, H, hH, hc => by
    let dd : Fin (n+1) → Y₁ := fun _ => Classical.arbitrary Y₁
    have hz : ∀ W, A 0 W = A 0 dd := fun W => hp _ W dd (by simp)
    have ha : Measurable (A 0 dd) := (hA _).comp measurable_prodMk_left
    have hAp (z : Y₁) (i : Fin n) :
        Measurable (Function.uncurry fun Z : Fin n → Y₁ => A i.succ (Fin.cons z Z)) :=
      (hA i.succ).comp ((Unfold.measurable_cons measurable_const measurable_fst).prodMk measurable_snd)
    have hpp (z : Y₁) (i : Fin n) (W W' : Fin n → Y₁) (hh : ∀ l, l < i → W l = W' l) :
        A i.succ (Fin.cons z W) = A i.succ (Fin.cons z W') := by
      refine hp _ _ _ (fun l => ?_)
      refine Fin.cases (by simp) (fun l => ?_) l
      simp only [Fin.cons_succ,Fin.succ_lt_succ_iff]
      exact hh l
    have hBp : Measurable fun Z : Fin n → Y₂ => ∏ i, B i.succ (Z i) :=
      Finset.measurable_fun_prod _ fun i _ => (hB i.succ).comp (measurable_pi_apply i)
    have hHc : Measurable fun p : Y₂ × (Fin n → Y₂) => H (Fin.cons p.1 p.2) :=
      hH.comp (Unfold.measurable_cons measurable_fst measurable_snd)
    have hcons : ∀ (z : Y₁) (Z : Fin n → Y₁),
        (fun i => q ((Fin.cons z Z : Fin (n + 1) → Y₁) i)) =
          (Fin.cons (q z) fun i => q (Z i) : Fin (n + 1) → Y₂) := by
      intro z Z
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    have hl : Measurable fun Z : Fin (n + 1) → Y₁ => (∏ i, A i Z (Z i)) * H fun i => q (Z i) :=
      (Finset.measurable_fun_prod _ fun i _ => (hA i).comp (measurable_id.prodMk (measurable_pi_apply i))).mul
        (hH.comp (measurable_pi_iff.2 fun i => hq.comp (measurable_pi_apply i)))
    have hr : Measurable fun Z : Fin (n + 1) → Y₂ => (∏ i, B i (Z i)) * H Z :=
      (Finset.measurable_fun_prod _ fun i _ => (hB i).comp (measurable_pi_apply i)).mul hH
    rw [Unfold.lintegral_pi_cons _ hl, Unfold.lintegral_pi_cons _ hr]
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hcons, hz]
    rcases isEmpty_or_nonempty Y₂ with hY | hY
    · have : IsEmpty Y₁ := ⟨fun z => hY.elim (q z)⟩
      simp [lintegral_of_isEmpty]
    have hm : Measurable fun p : Y₁ × (Fin n → Y₂) =>
        A 0 dd p.1 * ((∏ i, B i.succ (p.2 i)) * H (Fin.cons (q p.1) p.2)) :=
      (ha.comp measurable_fst).mul ((hBp.comp measurable_snd).mul
        (hHc.comp ((hq.comp measurable_fst).prodMk measurable_snd)))
    have hm' : Measurable fun p : Y₂ × (Fin n → Y₂) =>
        B 0 p.1 * ((∏ i, B i.succ (p.2 i)) * H (Fin.cons p.1 p.2)) :=
      ((hB 0).comp measurable_fst).mul ((hBp.comp measurable_snd).mul hHc)
    calc ∫⁻ z, ∫⁻ Z : Fin n → Y₁, A 0 dd z * (∏ i, A i.succ (Fin.cons z Z) (Z i)) *
          H (Fin.cons (q z) fun i => q (Z i)) ∂(Measure.pi fun _ => μ₁) ∂μ₁
        ≤ ∫⁻ z, ∫⁻ Z : Fin n → Y₂, A 0 dd z * ((∏ i, B i.succ (Z i)) * H (Fin.cons (q z) Z))
            ∂(Measure.pi fun _ => μ₂) ∂μ₁ := by
          refine lintegral_mono fun z => ?_
          have hHz : Measurable fun Z : Fin n → Y₂ => H (Fin.cons (q z) Z) :=
            hHc.comp measurable_prodMk_left
          have hHz' : Measurable fun Z : Fin n → Y₁ =>
              (∏ i, A i.succ (Fin.cons z Z) (Z i)) * H (Fin.cons (q z) fun i => q (Z i)) :=
            (Finset.measurable_fun_prod _ (fun i _ => (hAp z i).comp
                (measurable_id.prodMk (measurable_pi_apply i)))).mul (hHz.comp (measurable_pi_iff.2 fun i => hq.comp (measurable_pi_apply i)))
          have hHz2 : Measurable fun Z : Fin n → Y₂ =>
              (∏ i, B i.succ (Z i)) * H (Fin.cons (q z) Z) := hBp.mul hHz
          simp_rw [mul_assoc]
          rw [lintegral_const_mul _ hHz', lintegral_const_mul _ hHz2]
          refine mul_le_mul_right (triangular hq (hAp z) (hpp z)
            (fun i => hB i.succ) (fun i W => h i.succ (Fin.cons z W)) hHz fun i Z => ?_) _
          have h1 := hc i.succ (Fin.cons (q z) Z : Fin (n + 1) → Y₂)
          simpa only [Fin.cons_update] using h1
      _ = ∫⁻ Z : Fin n → Y₂, ∫⁻ z, A 0 dd z * ((∏ i, B i.succ (Z i)) * H (Fin.cons (q z) Z)) ∂μ₁
            ∂(Measure.pi fun _ => μ₂) := lintegral_lintegral_swap hm.aemeasurable
      _ ≤ ∫⁻ Z : Fin n → Y₂, ∫⁻ z, B 0 z * ((∏ i, B i.succ (Z i)) * H (Fin.cons z Z)) ∂μ₂
            ∂(Measure.pi fun _ => μ₂) := by
          refine lintegral_mono fun Z => ?_
          have hHZ : Measurable fun z : Y₂ => H (Fin.cons z Z) := hHc.comp measurable_prodMk_right
          have hl1 : Measurable fun z : Y₁ => A 0 dd z * H (Fin.cons (q z) Z) :=
            ha.mul (hHZ.comp hq)
          have hr1 : Measurable fun z : Y₂ => B 0 z * H (Fin.cons z Z) := (hB 0).mul hHZ
          simp_rw [mul_left_comm _ (∏ i, B i.succ (Z i))]
          rw [lintegral_const_mul _ hl1, lintegral_const_mul _ hr1]
          refine mul_le_mul_right (h 0 dd _ hHZ ?_) _
          have h1 := hc 0 (Fin.cons (Classical.arbitrary Y₂) Z : Fin (n + 1) → Y₂)
          simpa only [Fin.update_cons_zero] using h1
      _ = _ := by
          rw [← lintegral_lintegral_swap hm'.aemeasurable]
          simp_rw [mul_assoc]

abbrev Arm (r : ℕ) := Fin (r + 1) → Space

/-- A test on particle i can examine all segments preceding i. -/
structure Adapted {n r : ℕ} {Y : Type} [MeasurableSpace Y]
    (f : Fin n → (Fin n → Arm r) → Arm r → Y) : Prop where
  meas : ∀ i, Measurable (Function.uncurry (f i))
  past : ∀ i W W', (∀ l, l < i → W l = W' l) → f i W = f i W'

lemma Adapted.at_path {n r : ℕ} {Y : Type} [MeasurableSpace Y]
    {f : Fin n → (Fin n → Arm r) → Arm r → Y} (hf : Adapted f) (i : Fin n) (W) :
    Measurable (f i W) := (hf.meas i).comp measurable_prodMk_left

end Bulk.RareArms
