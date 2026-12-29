module

public import BoseGas2D.Gas.GridLowerAssembly
public import Gas.Rates
import Gas.Coins
import Gas.Retain
import Gas.InverseCurrent

/-! # A uniform loss per coin from a growing number of coins -/

public section
open Filter MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas

open Planar Rates FlagMix

theorem slack {M : ℕ} (hM : 1 ≤ M) :
    ∀ᶠ b : ℕ in atTop, 4 * step b ^ 12 ≤ step (M*b-1) ^ 10 ∧ step (M*b-1) ≤ 2 * step b := by
  have hp : 0 < step M := by unfold step; positivity
  filter_upwards [eventually_ge_atTop (2:ℕ),
    gap (by decide : 10 < 12) (by positivity : 0 < step M ^ 10 / 4)] with b hb hgap
  have hl := Nat.le_mul_of_pos_left b hM
  have hm : (0:ℝ) < (M*b-1:ℕ) := by exact_mod_cast (show 0 < M*b-1 by omega)
  have hs : step M * step b ≤ step (M*b-1) := by
    rw [step,step,step,← mul_inv,← Nat.cast_mul]
    exact inv_anti₀ hm (by exact_mod_cast Nat.sub_le (M*b) 1)
  constructor
  · refine le_trans ?_ (pow_le_pow_left₀ (by unfold step; positivity) hs 10)
    rw [mul_pow]
    linarith
  · have h : (b:ℝ) ≤ 2 * (M*b-1:ℕ) := by exact_mod_cast (show b ≤ 2*(M*b-1) by omega)
    rw [step,step]
    field_simp
    linarith

set_option maxHeartbeats 480000 in
theorem scaled_mix :
    ∃ (M : ℕ) (c W : ℝ) (k₀ : ℕ), 1 ≤ M ∧ 0 < c ∧ 0 < W ∧
    ∀ᶠ b : ℕ in atTop, ∀ σ : ℝ, W * step b ≤ σ →
      ∀ (k : ℕ) [NeZero k], k₀ ≤ k →
        GridLower.MixBounds k (M*b) (step b ^ 12) (step b ^ 24) (b*c) σ := by
  obtain ⟨M,p₀,v,k₀,hM,hp₀,hv,hvar⟩ := exists_current_bounds 1 one_pos
  obtain ⟨a,W,ha,hW,hop⟩ := inverse_current
  obtain ⟨i₀,hi⟩ := eventually_atTop.mp hop
  let c := min v (a/8)
  have hc : 0 < c := by unfold c; positivity
  have hcv : c ≤ v := min_le_left _ _
  have hca : c ≤ a/8 := min_le_right _ _
  refine ⟨M,c,2*W,max 2 k₀,hM,hc,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (i₀+1),positive,slack hM,
    vanishes (by decide : 0 < 12) (by positivity : 0 < p₀/2),
    vanishes (by decide : 0 < 12) (by norm_num : (0:ℝ)<1/8)]
    with b hb hp hsl hpv hp8
  have hMb := Nat.le_mul_of_pos_left b hM
  have hi' : i₀ ≤ M*b-1 := by omega
  intro σ hσ k inst hk w hw hf
  obtain ⟨hk2,hk'⟩ := max_le_iff.mp hk
  have hpos : 0 ≤ step b ^ 12 := by positivity
  have hp1 : step b ^ 12 ≤ 1 := by linarith
  have hh : ∀ F, 0 ≤ (w F).toReal := fun _ => ENNReal.toReal_nonneg
  rw [show 24 = 12*2 by decide,pow_mul] at hf
  have hr := fun V => toReal_rare (by positivity : 0 ≤ (step b ^ 12) ^ 2) hw V (hf V)
  refine ⟨ofReal_mul_sum_le hw (by positivity) ?_, fun x y => ofReal_mul_sum_le hw (by positivity) ?_⟩
  · refine le_sum_worstMean hpos hp1 (by linarith : 2 * step b ^ 12 ≤ p₀) _ ?_ hh hr
    intro μ hμ he
    refine (mul_le_mul_of_nonneg_left (hcv.trans (hvar k hk' μ he).2) (Nat.cast_nonneg b)).trans ?_
    rw [← integral_const_mul]
    exact integral_mono (Integrable.of_finite ..) (Integrable.of_finite ..)
      fun m => Groups.repeat_lower m M b
  · refine le_sum_worstMean hpos hp1 le_rfl _ ?_ hh hr
    intro μ hμ he
    have hz : 0 ≤ a * (1 + (supDist x y : ℝ)) ^ (-σ) := by positivity
    refine le_trans ?_ (two_ends (by positivity) (by linarith) he (M := M*b) x y hz ?_)
    · rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (b:ℝ) * c ≤ b * (a/8) := mul_le_mul_of_nonneg_left hca (by positivity)
        _ = b/8*a := by ring
        _ ≤ _ := by gcongr
    · intro ν hν hen
      have he' : ErasureBound (step (M*b-1) ^ 10) ν := fun S =>
        (hen S).trans (pow_le_pow_left₀ (by positivity) (by linarith [hsl.1]) _)
      refine le_trans ?_ (hi (M*b-1) hi' k hk2 ν he' x y)
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by simp) (neg_le_neg ?_)) ha.le
      nlinarith [hsl.2]

end BoseGas2D.Gas
