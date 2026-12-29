module

public import Bulk.CabinExterior

/-! # A lower bound for a weighted path integral from a first moment -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cabin
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)
open Basin (fac fac_mul fac_fin fac_shift)

def kept (b H : ℝ) := Real.exp (-(1+H/b)) * b

lemma kept_pos (hb : 0 < b) (H : ℝ) : 0 < kept b H :=
  mul_pos (Real.exp_pos _) hb

lemma tangent (H : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    ENNReal.ofReal (1+H+1) ≤ fac (1+H) * fac (-z) + ENNReal.ofReal z := by
  rw [fac_mul,fac,← ENNReal.ofReal_add (Real.exp_pos _).le hz]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (1+H+ -z)])

lemma discount {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ}
    (hf : Measurable F) (hn : ∀ p, 0 ≤ F p)
    (hb : 0 < b) (hH : 0 ≤ H) (hs : 0 < s) (hm : ENNReal.ofReal (b*s) ≤ μ Set.univ)
    (he : (∫⁻ p, ENNReal.ofReal (F p) ∂μ) ≤ ENNReal.ofReal (H*s)) :
    ENNReal.ofReal (kept b H*s) ≤ ∫⁻ p, fac (-F p) ∂μ := by
  have h₁ : 0 ≤ H/b := by positivity
  have ht := lintegral_mono (μ:=μ) (fun p => tangent (H/b) (hn p))
  have hf' : Measurable fun p => fac (1+H/b) * fac (-F p) := by unfold fac;fun_prop
  rw [lintegral_const,lintegral_add_left hf',lintegral_const_mul' _ _ (fac_fin _)] at ht
  rw [kept,mul_assoc,ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply fac_shift.mp
  apply (ENNReal.add_le_add_iff_right (show ENNReal.ofReal (H*s) ≠ ∞ from ENNReal.ofReal_ne_top)).mp
  refine le_trans ?_ (ht.trans (add_le_add le_rfl he))
  refine le_trans ?_ (mul_le_mul_right hm _)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (1+H/b+1)*(b*s) = b*s + H*s + b*s by field_simp]
  exact le_add_of_nonneg_right (by positivity)

end Bulk.Cabin
