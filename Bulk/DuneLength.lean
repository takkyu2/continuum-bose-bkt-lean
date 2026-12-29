module

public import Bulk.DuneSpan

/-! # A cycle long enough to amortize the volume but short enough for its internal repulsion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dune
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Half Lagoon Inlet Rivulet Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {o : Space} {L T s t h a b c d ε R x y z : ℝ}
    {C D A H B δ θ α u d₀ : ℝ} {n j k m i q N : ℕ} {U V K M : ℝ≥0∞}

structure Length (d T θ : ℝ) (i : ℕ) : Prop where
  long : 4 ≤ i
  light : i*T ≤ 5*θ*√d
  dense : 1 ≤ (i:ℝ)^3*θ*√d

lemma choose_length (hd : 0 < d) (hd' : d ≤ 1) (ht : 0 < T) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hc : (√T)^3 ≤ θ^2*d) : ∃ i, Length d T θ i := by
  let z := √(√T)
  have hz : 0 < z := by unfold z;positivity
  have hs : z^2 = √T := Real.sq_sqrt (by positivity)
  have h₁ : z^3 ≤ θ*√d := by
    have hp : (z^3)^2 ≤ (θ*√d)^2 := by
      rw [← pow_mul,mul_comm (3:ℕ),pow_mul,hs,mul_pow,Real.sq_sqrt hd.le]
      exact hc
    exact le_of_sq_le_sq hp (by positivity)
  have h₂ : z ≤ 1 := by
    have he := h₁.trans (mul_le_one₀ hθ' (by positivity) (Real.sqrt_le_one.mpr hd'))
    by_contra! hh
    exact (not_lt.mpr he) (one_lt_pow₀ hh (by decide))
  let i := ⌈4/z⌉₊
  have h₀ : 4 ≤ (i:ℝ)*z := (div_le_iff₀ hz).mp (Nat.le_ceil _)
  have h₃ : (i:ℝ)*z ≤ 5 := by
    have hh : (i:ℝ) < 4/z+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [mul_lt_mul_of_pos_right hh hz,div_mul_cancel₀ (4:ℝ) hz.ne']
  refine ⟨i,?_,?_,?_⟩
  · exact_mod_cast (h₀.trans (mul_le_of_le_one_right (by positivity) h₂))
  · have he : T = z*z^3 := by rw [← Real.sq_sqrt ht.le,← hs];ring
    rw [he,← mul_assoc,mul_assoc (5:ℝ)]
    exact mul_le_mul h₃ h₁ (by positivity) (by norm_num)
  · have hp := one_le_pow₀ (n:=3) (show 1 ≤ (i:ℝ)*z by linarith)
    rw [mul_pow] at hp
    rw [mul_assoc]
    exact hp.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))

end Bulk.Dune
