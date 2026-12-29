module

public import Bulk.BrookBill

/-! # A linear lower bound for adding the whole cycle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Brook
open MeasureTheory Metric Chessboard RareArms Cove LoopBounds Filter Topology
open scoped ENNReal Nat
variable {μ : Measure Space} [SigmaFinite μ] {A : Ker μ} {x y z o : Space}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V B : ℝ≥0∞}
    {v : Space → ℝ≥0∞}
open BoseGas2D.Gas (links pairSum)
open BoseGas2D.Gas.LoopBounds

lemma tangent (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ) :
    ENNReal.ofReal a + ENNReal.ofReal a ≤
      ENNReal.ofReal b + (ENNReal.ofReal c +
        ENNReal.ofReal (Real.exp (2*a)) * ENNReal.ofReal (Real.exp (-(b+c)))) := by
  have h := Real.add_one_le_exp (2*a + -(b+c))
  rw [Real.exp_add] at h
  by_cases hc : 0 ≤ c
  · rw [← ENNReal.ofReal_add ha ha,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_add hc (by positivity),← ENNReal.ofReal_add hb (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hc),zero_add,← ENNReal.ofReal_add ha ha,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_add hb (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma subtract {X Y Z : ℝ≥0∞} (hX : X ≠ ∞) (ht : X+X ≤ Y+Z) (hy : Y ≤ X) :
    X ≤ Z :=
  (ENNReal.add_le_add_iff_left hX).mp (ht.trans (add_le_add hy le_rfl))

lemma linear_lower {S : Type*} [MeasurableSpace S] {ν : Measure S}
    {D : S → ℝ≥0∞} {E F : S → ℝ}
    (ha : 0 ≤ a) (hD : Measurable D) (hE : Measurable E) (hF : Measurable F)
    (h₀ : ∀ w, 0 ≤ E w) (hf : (∫⁻ w, D w ∂ν) ≠ ∞)
    (hself : (∫⁻ w, D w * ENNReal.ofReal (E w) ∂ν) ≤ (∫⁻ w, D w ∂ν) * ENNReal.ofReal a) :
    (∫⁻ w, D w ∂ν) * ENNReal.ofReal a ≤
      (∫⁻ w, D w * ENNReal.ofReal (F w) ∂ν) +
      ENNReal.ofReal (Real.exp (2*a)) *
        ∫⁻ w, D w * ENNReal.ofReal (Real.exp (-(E w+F w))) ∂ν := by
  refine subtract (ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top) ?_ hself
  have hm : Measurable fun w => D w * ENNReal.ofReal (Real.exp (-(E w+F w))) := by fun_prop
  have he : Measurable fun w => D w * ENNReal.ofReal (E w) := hD.mul hE.ennreal_ofReal
  have hg : Measurable fun w => D w * ENNReal.ofReal (F w) := hD.mul hF.ennreal_ofReal
  rw [← lintegral_const_mul _ hm,← lintegral_add_left hg,← lintegral_add_left he,
    ← lintegral_mul_const _ hD,← lintegral_add_left (hD.mul_const _)]
  refine lintegral_mono fun w => ?_
  rw [mul_left_comm (ENNReal.ofReal (Real.exp (2*a))),← mul_add,← mul_add,← mul_add]
  exact mul_le_mul_right (tangent ha (h₀ w) (F w)) _

end Bulk.Brook
