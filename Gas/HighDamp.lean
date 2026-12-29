module

public import Gas.HighMix
public import Gas.DetectMany

/-! # A two-parameter error bound for a flat-phase obstruction -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Phase

open MeasureTheory Finset Planar Sparse Rates Filter
open scoped ENNReal

theorem decay :
    ∃ M k₀ : ℕ, 1 ≤ M ∧ 1 ≤ k₀ ∧ ∀ᶠ b : ℕ in atTop,
      ∀ (n : ℕ) [NeZero n], k₀ ≤ n →
        ∀ (μ : Measure (Mask n)) [IsProbabilityMeasure μ], ErasureBound (2*Rates.step b^12) μ →
        ∀ z : Plane, |z 0| ≤ 1/2 →
          μ.real {m | ¬damp M z m (rate z)} ≤ Rates.step b^4 * Rates.step n^8 := by
  obtain ⟨M,p,hM,hp,hp1,h⟩ := some_damped
  let x := p/2
  have hx : 0 < x := by unfold x;positivity
  have hx1 : x < 1 := by unfold x;linarith
  obtain ⟨k,hk⟩ := eventually_atTop.mp (freq_poly hx hx1 16)
  refine ⟨M,max 2 k,hM,by omega,?_⟩
  filter_upwards [positive,gap (by decide : 8 < 12) (half_pos hx),
    vanishes (by decide : 0 < 12) (half_pos (pow_pos hx (4*16+1)))] with b hb hq hq'
  intro n inst hn μ _ hμ z hz
  let B := {m : Mask n | ¬damp M z m (rate z)}
  have he (hB : 0 < μ.real B)
      (hs : ∀ S : Finset (Edge n), ∫ m in B, freq S m ∂μ ≤ μ.real B * (4*x)^S.card) :
      False := by
    let _ := mix_prob hB
    have hν := erasure_mono (by positivity : 0 ≤ 4*x) (by unfold x;linarith : 4*x ≤ 4*p)
      (mix_bound hB hs)
    refine h n ((le_max_left _ _).trans hn) _ hν z hz ?_
    filter_upwards [mix_support μ B] with m hm
    obtain ⟨u,m',hg,rfl⟩ := hm
    exact fun hf => hg (shift_damp u m' hf)
  have h₁ : μ.real B ≤ Rates.step b^8 := by
    by_contra! hy
    exact he (lt_trans (by positivity) hy) (freq_rare hx (by positivity) hμ
      (le_trans (by linarith : 2*Rates.step b^12 ≤ Rates.step b^8*x)
        (mul_le_mul_of_nonneg_right hy.le hx.le)))
  have hn' : 0 < Rates.step n := inv_pos.mpr (by exact_mod_cast NeZero.pos n)
  have h₂ : μ.real B ≤ Rates.step n^16 := by
    by_contra! hy
    exact he (lt_trans (by positivity) hy) (hk n ((le_max_right _ _).trans hn) μ
      (erasure_mono (by positivity)
        (by simpa only [mul_comm] using (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp hq') hμ) B hy.le)
  apply (sq_le_sq₀ measureReal_nonneg (by positivity)).mp
  change μ.real B ^ 2 ≤ _
  rw [sq,mul_pow,← pow_mul,← pow_mul]
  exact mul_le_mul h₁ h₂ measureReal_nonneg (by positivity)

end BoseGas2D.Gas.Phase
