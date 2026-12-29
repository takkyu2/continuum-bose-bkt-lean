module

public import Gas.HighDamp
public import Gas.MaskBound

/-! # Uniform polynomial error after averaging over the flags -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Phase

open MeasureTheory Finset Planar Sparse Rates Filter
open scoped ENNReal

open FlagMix

def residue (b k : ℕ) := Rates.step b^4 * Rates.step k^8

lemma residue_ok {b k : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) :
    0 ≤ residue b k ∧ residue b k ≤ 1 := by
  have h (n : ℕ) (hn : 1 ≤ n) : Rates.step n ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have hp (n : ℕ) : 0 ≤ Rates.step n := by unfold Rates.step;positivity
  exact ⟨mul_nonneg (by have := hp b; positivity) (by have := hp k; positivity),
    mul_le_one₀ (pow_le_one₀ (hp b) (h b hb)) (by have := hp k; positivity)
      (pow_le_one₀ (hp k) (h k hk))⟩

theorem high_mask :
    ∃ M k₀ : ℕ, 1 ≤ M ∧ 1 ≤ k₀ ∧ ∀ᶠ b : ℕ in atTop,
      ∀ (k : ℕ) [NeZero k], k₀ ≤ k →
        MaskBound k M (Rates.step b^12) (Rates.step b^24) (residue b k) := by
  obtain ⟨M,k₀,hM,hk₀,H⟩ := decay
  refine ⟨M,k₀,hM,hk₀,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ),positive,below one_pos] with b h hb hp hp1
  intro k inst hk w hw hrare z hz r
  have hs := rate_bounds hz
  have hi : 0 ≤ 1 - rate z ^ r := sub_nonneg.mpr (pow_le_one₀ hs.1 hs.2)
  have hu := residue_ok hb (hk₀.trans hk)
  refine ofReal_mul_sum_le hw (mul_nonneg (sub_nonneg.mpr hu.2) hi) ?_
  refine le_sum_worstMean (by positivity : 0 ≤ Rates.step b ^ 12)
    (pow_le_one₀ hp.le hp1) le_rfl (charge M r z) ?_ (fun F => ENNReal.toReal_nonneg) ?_
  · intro μ instμ hμ
    let B := {m : Mask k | ¬ damp M z m (rate z)}
    have hm : MeasurableSet B := (Set.toFinite _).measurableSet
    have he : charge M r z (n := k) = Bᶜ.indicator (fun _ => 1 - rate z ^ r) := by
      classical
      ext m
      simp [Set.indicator,charge,B]
    rw [he,integral_indicator_const _ hm.compl,smul_eq_mul,probReal_compl_eq_one_sub hm]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (h k hk μ hμ z hz) _) hi
  · intro U
    rw [← pow_mul (Rates.step b) 12 2]
    exact toReal_rare (by positivity) hw U (hrare U)

end BoseGas2D.Gas.Phase
