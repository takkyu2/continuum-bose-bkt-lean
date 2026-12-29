module

public import Bulk.InwardGuard

/-! # Controlling interaction by the heat distribution at each observation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inward
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → Space} {g : Ω' → Space}

def Blur (L t C : ℝ) (x : Space) (μ : Measure Ω) (f : Ω → Space) : Prop :=
  ∀ (u : ℝ), 0 < u → ∀ z, (∫⁻ w, hop L u (f w) z ∂μ) ≤ ENNReal.ofReal C * hop L (t+u) x z

lemma swap (L t : ℝ) (x z : Space) : hop L t x z = hop L t z x :=
  pheat_sub_comm _ _ _ _

lemma Blur.flip (hf : Blur L t C x μ f) (hu : 0 < u) (z : Space) :
    (∫⁻ w, hop L u z (f w) ∂μ) ≤ ENNReal.ofReal C * hop L (t+u) z x := by
  simp_rw [swap L u z,swap L (t+u) z]
  exact hf u hu z

lemma Blur.cost (hf : Blur L t B x μ f) (h : Guard v C R) (l : ℕ) (z : Space) :
    (∫⁻ w, potential v L l (f w) z ∂μ) ≤
      ENNReal.ofReal (C*B) * hop L (t+1) x z := by
  refine le_trans (lintegral_mono fun w => h.bound L l (f w) z) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul h.pos.le,mul_assoc]
  exact mul_le_mul_right (hf _ one_pos _) _

lemma Blur.contact (hf : Blur L t B x μ f) (hg : Blur L s A y ν g)
    (hs : 0 ≤ s) (ha : 0 ≤ A) (h : Guard v C R) (l : ℕ) :
    (∫⁻ w, ∫⁻ z, potential v L l (f w) (g z) ∂ν ∂μ) ≤
      ENNReal.ofReal (C*A*B) * hop L (t+(s+1)) x y := by
  have hw (w) : (∫⁻ z, potential v L l (f w) (g z) ∂ν) ≤
      (ENNReal.ofReal C * ENNReal.ofReal A) * hop L (s+1) (f w) y := by
    refine le_trans (lintegral_mono fun z => h.bound L l (f w) (g z)) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_assoc]
    exact mul_le_mul_right (hg.flip one_pos (f w)) _
  refine le_trans (lintegral_mono hw) ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.ofReal_mul (mul_nonneg h.pos.le ha),ENNReal.ofReal_mul h.pos.le,mul_assoc (_ * _)]
  exact mul_le_mul_right (hf (s+1) (by positivity) _) _

end Bulk.Inward
