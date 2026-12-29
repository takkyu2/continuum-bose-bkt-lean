module

public import Bulk.BasinBoost

/-! # A negative position weight between two constant fugacities -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Basin
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet Current
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {f : Space → ℝ} {o p : Space} {L T s t h a b c d ε R x y z : ℝ}
    {n j k m i q N : ℕ} {U V K M : ℝ≥0∞} {Z Y : ℕ → ℝ≥0∞}

def reduce (a : ℝ) (f : Space → ℝ) := tilt 0 (-a) f

lemma red_meas (hf : Measurable f) (a : ℝ) : Measurable (reduce a f) := tilt_meas _ _ hf

lemma red_per (hf : ∀ p u, f (p+period L u) = f p) (a : ℝ) : Periodic L (reduce a f) := by
  intro u p; simp [reduce,tilt,hf]

lemma red_le (ha : 0 ≤ a) (hf : ∀ p, 0 ≤ f p) (p : Space) : reduce a f p ≤ 1 := by
  rw [reduce,tilt,ENNReal.ofReal_le_one,Real.exp_le_one_iff,zero_add]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hf p)

lemma red_ge (ha : 0 ≤ a) (hf : ∀ p, f p ≤ 1) (p : Space) : 1 ≤ fac a * reduce a f p := by
  change 1 ≤ fac a * fac (0 + -a*f p)
  rw [fac_mul,← fac_zero,fac_le]
  linarith [mul_le_mul_of_nonneg_left (hf p) ha]

lemma red_total (v : Space → ℝ≥0∞) (L T a : ℝ) (f : Space → ℝ) (n : ℕ) :
    total v L (1/T) (reduce a f) n = laplace v L T (-a) f n := by
  rw [reduce,cancel_tilt]
  simp

lemma red_mass (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (ha : 0 ≤ a)
    (hf : ∀ p, 0 ≤ f p) (hf' : ∀ p, f p ≤ 1) (n : ℕ) :
    total v L (1/T) (reduce a f) n ≤ Surf.Z v L T n ∧
      fac (-(a*n)) * Surf.Z v L T n ≤ total v L (1/T) (reduce a f) n := by
  constructor
  · have he := Reef.stop_branch hv hL hT n 1
    simp only [one_mul] at he
    rw [← he]
    exact mul_le_mul_right (lintegral_mono fun P =>
      mul_le_of_le_one_left' (factors_le (red_le ha hf) P)) _
  rw [← Reef.stop_branch hv hL hT]
  refine mul_le_mul_right (lintegral_mono fun P => mul_le_mul_left ?_ _) _
  have hh : ∑ i, f (P i) ≤ n := by
    simpa using sum_le_sum (s:=univ) fun i _ => hf' (P i)
  rw [reduce,factors_tilt]
  exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hh ha])))

end Bulk.Basin
