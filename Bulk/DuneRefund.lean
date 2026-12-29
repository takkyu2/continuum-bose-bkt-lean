module

public import Bulk.DuneParticles
public import Bulk.DuneLength

/-! # Exponential suppression dominates the remaining local volume -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dune
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Half Lagoon Inlet Rivulet Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {o : Space} {L T s t h a b c d ε R x y z : ℝ}
    {C D A H B δ θ α u d₀ : ℝ} {n j k m i q N : ℕ} {U V K M : ℝ≥0∞}

variable {Λ : ℝ}

lemma wage (h : Span δ H ε Λ) (w : Size d T Λ s q)
    (i : ℕ) : (i:ℝ)*Brook.G^2 ≤ δ*(d*(1/T))*(i*q:ℕ) := by
  have hu := h.pay.trans (mul_le_mul_of_nonneg_left w.low h.slope.le)
  rw [w.time] at hu
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg i)).trans_eq ?_
  push_cast;ring

lemma G_sq : 1 ≤ Brook.G^2 := one_le_pow₀ Brook.G_one

lemma rent (w : Size d T Λ s q) (h : Span δ H ε Λ) (i : ℕ) :
    let a := δ*(d*(1/T))
    let b := a*(i*q:ℕ)
    charge i (i*q) a b ≤ fac (4*b) := by
  intro a b
  have he : (ENNReal.ofReal Brook.G ^ 2)^i ≤ fac b := by
    have hh : Brook.G^2 ≤ Real.exp (Brook.G^2) := by linarith [Real.add_one_le_exp (Brook.G^2)]
    rw [← ENNReal.ofReal_pow Brook.G_pos.le,← ENNReal.ofReal_pow (sq_nonneg _),fac]
    apply ENNReal.ofReal_le_ofReal
    refine (pow_le_pow_left₀ (sq_nonneg _) hh i).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    exact wage h w i
  unfold charge
  refine (mul_le_mul_left he (fac (2*b+(i*q:ℕ)*a))).trans_eq ?_
  rw [fac_mul,mul_comm ((i*q:ℕ):ℝ) a]
  change fac (b+(2*b+b)) = _
  congr 1;ring

lemma refund (w : Size d T Λ s q) (e : Length d T θ i) (hD : 0 < D)
    (h : 2*D*width Λ^3*θ ≤ 1) (hb : (i:ℝ)*Brook.G^2 ≤ b) :
    2*(D*particles d s) ≤ Real.exp (4*b) := by
  have hl := (le_mul_of_one_le_right (Nat.cast_nonneg i) G_sq).trans hb
  have h₁ : 2*(D*particles d s) ≤ (i:ℝ)^3 := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr w.density)
    have hu := pow_le_pow_left₀ (mul_nonneg w.radius_pos.le (Real.sqrt_nonneg _)) w.scales.2.2 3
    rw [← w.units] at hu
    have hp := mul_le_mul_of_nonneg_left e.dense (show 0 ≤ 2*D*width Λ^3 by
      have := width_pos w.one;positivity)
    have hq := mul_le_mul_of_nonneg_right h (show 0 ≤ (i:ℝ)^3*√d by positivity)
    linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*D by positivity)]
  have h₀ := (Nat.cast_nonneg i).trans hl
  refine h₁.trans (le_trans ?_ (Real.pow_div_factorial_le_exp (4*b) (by positivity) 3))
  norm_num [Nat.factorial]
  linarith [pow_le_pow_left₀ (Nat.cast_nonneg i) hl 3,pow_nonneg h₀ 3]

end Bulk.Dune
