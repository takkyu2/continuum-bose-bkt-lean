module

public import Bulk.BasinReduce

/-! # A tangent bound for a negative total occupation tilt -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Basin
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet Current
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {f : Space → ℝ} {o p : Space} {L T s t h a b c d ε R x y z : ℝ}
    {n j k m i q N : ℕ} {U V K M : ℝ≥0∞} {Z Y : ℕ → ℝ≥0∞}

lemma tangent (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    fac (a*x) * fac (-(a*y)) +
        (fac (a*x)*ENNReal.ofReal a) * (ENNReal.ofReal y * fac (-(a*y))) ≤
      1 + (fac (a*x)*ENNReal.ofReal a) * (ENNReal.ofReal x * fac (-(a*y))) := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a*(y-x)))
    (Real.exp_pos (a*x + -(a*y))).le
  rw [← Real.exp_add,show a*(y-x)+(a*x + -(a*y))=0 by ring,Real.exp_zero,
    Real.exp_add] at hh
  have he : Real.exp (a*x) * Real.exp (-(a*y)) +
        (Real.exp (a*x)*a) * (y * Real.exp (-(a*y))) ≤
      1 + (Real.exp (a*x)*a) * (x * Real.exp (-(a*y))) := by linarith
  have h := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_one] at h
  simp only [ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_mul hx,
    ENNReal.ofReal_mul hy,ENNReal.ofReal_mul (show 0 ≤ Real.exp (a*x) * a by positivity)] at h
  exact h

def reading (f : Space → ℝ) (P : Vec Space n) := probe (fun p => ENNReal.ofReal (f p)) P

lemma reading_meas (hf : Measurable f) (n : ℕ) : Measurable (reading (n:=n) f) :=
  by unfold reading probe;fun_prop

lemma tangent_weight (v : Space → ℝ≥0∞) (L t : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hf : ∀ p, 0 ≤ f p) (P : Vec Space n) :
    fac (a*x) * weight v L t (reduce a f) P +
      (fac (a*x)*ENNReal.ofReal a) * (reading f P * weight v L t (reduce a f) P) ≤
      symHeat v L t P P + (fac (a*x)*ENNReal.ofReal a) *
        (ENNReal.ofReal x * weight v L t (reduce a f) P) := by
  have hh := mul_le_mul_left
    (tangent ha hx (sum_nonneg (s:=univ) fun i _ => hf (P i))) (symHeat v L t P P)
  simp only [ENNReal.ofReal_sum_of_nonneg (fun i _ => hf (P i)),add_mul,one_mul,mul_assoc] at hh
  simp only [weight,reduce,factors_tilt,mul_zero,zero_add,neg_mul,reading,probe,mul_assoc]
  exact hh

end Bulk.Basin
