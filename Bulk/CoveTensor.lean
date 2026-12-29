module

public import Bulk.CoveHead

/-! # Factoring the two-particle block through one free propagation step -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

open Half

lemma duo_int {S : Type} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν]
    {f : Vec S 2 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ Z, f Z ∂Measure.pi fun _ => ν) = ∫⁻ a, ∫⁻ b, f (duo a b) ∂ν ∂ν := by
  rw [Unfold.lintegral_pi_cons _ hf]
  refine lintegral_congr fun a => ?_
  have h : Measurable fun X : Vec S 1 => f (put a X) := hf.comp (by fun_prop)
  unfold put at h
  rw [Unfold.lintegral_pi_cons _ h]
  simp only [Measure.pi_of_empty (fun _ : Fin 0 => ν) Fin.elim0,lintegral_dirac] <;> rfl

lemma tensor {S : Type} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν]
    {f : Vec S 2 → ℝ≥0∞} {g : Vec S n → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ Z : Vec S (n+2), f (duo (Z 0) ((drop Z) 0)) * g (drop (drop Z)) ∂Measure.pi fun _ => ν) =
      (∫⁻ Z, f Z ∂Measure.pi fun _ => ν) * (∫⁻ X, g X ∂Measure.pi fun _ => ν) := by
  have h : Measurable fun Z : Vec S (n+2) => f (duo (Z 0) ((drop Z) 0)) * g (drop (drop Z)) := by
    unfold duo; fun_prop
  rw [Unfold.lintegral_pi_cons _ h,duo_int ν hf,← lintegral_mul_const _ (by unfold duo; fun_prop)]
  refine lintegral_congr fun a => ?_
  have ha : Measurable fun b => f (duo a b) := by unfold duo; fun_prop
  exact int_split ν ha hg

lemma pair_step (v : Space → ℝ≥0∞) (L : ℝ) (hh : 0 < s) (m : ℕ) (x y a b : Space)
    (X Y : Vec Space n) :
    steps v L s m 0 (put x (put y X)) (put a (put b Y)) ≤
      steps v L s m 0 (duo x y) (duo a b) * steps v L s m 0 X Y := by
  unfold steps
  simp only [Cut.ofReal_gridKernel_zero hh,split_free hh]
  rw [mul_mul_mul_comm (ENNReal.ofReal (Real.exp _)) _ (ENNReal.ofReal (Real.exp _)) _,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,← mul_add]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (split_energy v L m x y X) (neg_nonpos.mpr hh.le)))) _

end Bulk.Cove
