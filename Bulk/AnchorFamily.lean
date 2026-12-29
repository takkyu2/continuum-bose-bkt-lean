-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-- Adapted from Bulk.UnfoldFold to allow distinct prescribed endpoints for every leg.
module

public import Bulk.HarborIntegral

/-! # A change of path weights with distinct initial and terminal points -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Anchor
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Estuary Classical
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_blocks)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s h d b x R A H c δ θ C ε α η : ℝ}
    {n m j k r l a p : ℕ} {O : Fin m → Space} {y z o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Canal Deck Bay Wire Sail Basin
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim pairSum_nonneg lintegral_comp_relabel)
variable {Y : Paths n j} {ρ : Perm (Fin n)} {e : Deck.Map (Fin n) (k+1) r}
    {hn : n = r*(k+1+1)+p} {σ : Perm (Back r p)} {X : Canal.Matrix r (k+1) j}
    {Z : Back r p → Leg j} {P : Vec Space r} {W : Paths (r+p) j}
open Inlet Cut Unfold

theorem change_family {S A : Type*} [MeasurableSpace S] (act : A → S → S) (e : A)
    (he : ∀ w, act e w = w) {ν ν' : Measure S} [SigmaFinite ν] [SigmaFinite ν']
    {n : ℕ} {D D' : Fin n → S → ℝ≥0∞} (hD : ∀ i, Measurable (D i))
    (hD' : ∀ i, Measurable (D' i))
    (hfold : ∀ i, ∀ G : S → ℝ≥0∞, Measurable G → (∀ c w, G (act c w) = G w) →
      ∫⁻ w, D i w * G w ∂ν = ∫⁻ w, D' i w * G w ∂ν') {G : (Fin n → S) → ℝ≥0∞}
    (hG : Measurable G) (hp : ∀ (c : Fin n → A) w, G (fun i => act (c i) (w i)) = G w) :
    ∫⁻ w, (∏ i, D i (w i)) * G w ∂(Measure.pi fun _ => ν) =
      ∫⁻ w, (∏ i, D' i (w i)) * G w ∂(Measure.pi fun _ => ν') := by
  induction n with
  | zero =>
    rw [lintegral_pi_isEmpty _ _ Fin.elim0, lintegral_pi_isEmpty _ _ Fin.elim0]
    simp
  | succ n ih =>
    have hprod {m : ℕ} {E : Fin m → S → ℝ≥0∞} (hE : ∀ i, Measurable (E i)) :
        Measurable fun w : Fin m → S => ∏ i, E i (w i) :=
      Finset.measurable_fun_prod _ fun i _ => (hE i).comp (measurable_pi_apply i)
    have h₁ (i : Fin n) := hD i.succ
    have h₂ (i : Fin n) := hD' i.succ
    have hGc : Measurable fun p : S × (Fin n → S) => G (Fin.cons p.1 p.2) :=
      hG.comp (measurable_cons measurable_fst measurable_snd)
    have hGx : ∀ x, Measurable fun w : Fin n → S => G (Fin.cons x w) := fun x =>
      hGc.comp (measurable_const.prodMk measurable_id)
    have hcons : ∀ (c₀ : A) (c : Fin n → A) (x : S) (w : Fin n → S),
        G (Fin.cons (act c₀ x) fun i => act (c i) (w i)) = G (Fin.cons x w) := by
      intro c₀ c x w
      rw [← hp (Fin.cons c₀ c : Fin (n + 1) → A) (Fin.cons x w)]
      congr 1
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [lintegral_pi_cons _ (measurable_mul (hprod hD) hG),
      lintegral_pi_cons _ (measurable_mul (hprod hD') hG)]
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]
    calc _ = ∫⁻ x, D 0 x * ∫⁻ w : Fin n → S, (∏ i, D' i.succ (w i)) * G (Fin.cons x w)
          ∂(Measure.pi fun _ => ν') ∂ν := by
          refine lintegral_congr fun x => ?_
          rw [lintegral_const_mul _ (measurable_mul (hprod h₁) (hGx x)),
            ih h₁ h₂ (fun i => hfold i.succ) (hGx x) fun c w => ?_]
          have h1 := hcons e c x w
          rwa [he] at h1
      _ = ∫⁻ x, D' 0 x * ∫⁻ w : Fin n → S, (∏ i, D' i.succ (w i)) * G (Fin.cons x w)
          ∂(Measure.pi fun _ => ν') ∂ν' := by
          refine hfold 0 _ ?_ fun c x => ?_
          · exact Measurable.lintegral_prod_right' (f := fun p : S × (Fin n → S) =>
              (∏ i, D' i.succ (p.2 i)) * G (Fin.cons p.1 p.2))
              (((hprod h₂).comp measurable_snd).mul hGc)
          · refine lintegral_congr fun w => ?_
            have h1 := hcons c (fun _ => e) x w
            simp_rw [he] at h1
            rw [h1]
      _ = _ := by
          refine lintegral_congr fun x => ?_
          rw [lintegral_const_mul _ (measurable_mul (hprod h₂) (hGx x))]

end Bulk.Anchor
