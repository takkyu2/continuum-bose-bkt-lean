module

public import Bulk.RatioScan

/-! # The logarithmic canonical particle cost -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.AddOne

open Filter Topology
variable {Z : ℕ → ℝ} {k n m : ℕ} {δ x a C T : ℝ}

lemma lower (hT : 0 < T) (hz : ∀ i, 0 < Z i) (hk : 0 < k) (hδ : 0 ≤ δ)
    (hs : slow Z δ (n+k)) (h : a*k ≤ -T*Real.log (Z (n+k)) + T*Real.log (Z n)) :
    Real.exp (a/T) ≤ step Z n + k*δ := by
  apply future hz hk hδ hs
  rw [← le_div_iff₀ (hz _),← Real.le_log_iff_exp_le (div_pos (hz _) (hz _)),Real.log_div
    (hz _).ne' (hz _).ne',div_mul_eq_mul_div,div_le_iff₀ hT]
  linarith only [h]

lemma upper (hT : 0 < T) (hz : ∀ i, 0 < Z i) (hk : 0 < k) (hδ : 0 ≤ δ) (hkn : k ≤ n+1)
    (hs : slow Z δ (n+1)) (h : -T*Real.log (Z (n+1)) + T*Real.log (Z (n+1-k)) ≤ C*k) :
    step Z n ≤ Real.exp (C/T) + k*δ := by
  apply past hz hk hδ hkn hs
  rw [← div_le_iff₀ (hz _),← Real.log_le_iff_le_exp (div_pos (hz _) (hz _)),Real.log_div
    (hz _).ne' (hz _).ne',div_mul_eq_mul_div,le_div_iff₀ hT]
  linarith only [h]

def slack (a C T : ℝ) :=
  min (Real.exp (a/T) - Real.exp ((a/2)/T)) (Real.exp ((2*C)/T) - Real.exp (C/T))

lemma slack_pos (ha : 0 < a) (hC : 0 < C) (hT : 0 < T) :
    0 < slack a C T := by
  simp only [slack,lt_min_iff,sub_pos,Real.exp_lt_exp,div_lt_div_iff_of_pos_right hT]
  constructor <;> linarith

lemma cost (hT : 0 < T) (hz : ∀ i, 0 < Z i)
    (hl : Real.exp (a/T) ≤ step Z n + k*δ)
    (hu : step Z n ≤ Real.exp (C/T) + k*δ) (he : k*δ ≤ slack a C T) :
    a/2 ≤ -T*Real.log (Z (n+1)) + T*Real.log (Z n) ∧
    -T*Real.log (Z (n+1)) + T*Real.log (Z n) ≤ 2*C := by
  have hp : 0 < step Z n := div_pos (hz _) (hz _)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp he
  have hh := (Real.le_log_iff_exp_le hp).mpr
    (show Real.exp ((a/2)/T) ≤ step Z n by linarith)
  have hc := (Real.log_le_iff_le_exp hp).mpr
    (show step Z n ≤ Real.exp (2*C/T) by linarith)
  rw [div_le_iff₀ hT,step,Real.log_div (hz _).ne' (hz _).ne'] at hh
  rw [le_div_iff₀ hT,step,Real.log_div (hz _).ne' (hz _).ne'] at hc
  constructor <;> linarith only [hh,hc]

end Bulk.AddOne
