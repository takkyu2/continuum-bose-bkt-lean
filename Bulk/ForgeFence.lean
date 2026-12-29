module

public import Bulk.ForgeBill

/-! # Fees from the two separated sets of endpoints -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Forge
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Bay (Paths)
open Haven
variable {μ ν : Measure (Paths n j)} {x' y' : Space} {P Q : Paths n j}
open Inward
variable {S : Finset ι} {X Y : ι → Space} {M z₀ : ℝ}
variable {U₁ U₂ : Finset Space} {π : Perm (Fin n)}


structure Fence (L b D : ℝ) (x : Space) (U : Finset Space) : Prop where
  card : (U.card:ℝ) ≤ D
  sep : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → b ≤ torusNorm L (p-q)
  away : ∀ p ∈ U, b ≤ torusNorm L (p-x)

def face (β u : ℝ) (w : Fin n) (U₁ U₂ : Finset Space) :=
  if ago β u w ≤ left β u w then U₁ else U₂

lemma Fence.face (h₁ : Fence L b D x U₁) (h₂ : Fence L b D y U₂) (β u : ℝ) (w : Fin n) :
    Fence L b D (source β u w x y) (Forge.face β u w U₁ U₂) := by
  unfold Forge.face source;split <;>assumption

def fee (L h : ℝ) (U₁ U₂ : Finset Space) (P : Paths n j) :=
  ENNReal.ofReal h * ∑ u, ∑ i, ∑ w : Fin n, ∑ z ∈ face (duration h j) (phase h u) w U₁ U₂,
    hop L (age (duration h j) (phase h u) w+1) (P i u) z

lemma fee_meas (L h : ℝ) (U₁ U₂ : Finset Space) (n j : ℕ) :
    Measurable (fee (n:=n) (j:=j) L h U₁ U₂) := by
  unfold fee
  exact measurable_const.mul (Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ =>
    Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ => by fun_prop)

lemma one (hh : 0 < h) (hL : 2*√(1+n*duration h j) < L)
    (hs : 0 < b) (hl : b ≤ L) (hm : 0 < M)
    (h₁ : Fence L b D x U₁) (h₂ : Fence L b D y U₂)
    (hp : Smooth L h B x y μ) (u : Fin (j+1)) (i w : Fin n) :
    (∫⁻ P, ∑ z ∈ face (duration h j) (phase h u) w U₁ U₂,
      hop L (age (duration h j) (phase h u) w+1) (P i u) z ∂μ) ≤
      ENNReal.ofReal B * ENNReal.ofReal (bill (duration h j) (phase h u) b M D i w) := by
  have hw := h₁.face h₂ (duration h j) (phase h u) w
  have hd := duration_pos hh j
  have ht := age_nn hd (phase_nn hh u) (phase_le hh u) w
  rw [lintegral_finsetSum _ (fun _ _ => by fun_prop)]
  refine le_trans (sum_le_sum fun z _ => hp i u (age (duration h j) (phase h u) w+1) (by positivity) z) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_right (heat hd (phase_nn hh u) (phase_le hh u) hL hs hl hm hw.card i w
    (X:=id) hw.sep hw.away) _

end Bulk.Forge
