module

public import Gas.Sparse

/-! # Conditioning on any event of fixed positive probability -/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace BoseGas2D.Gas.Sparse
open Planar

variable {n : ℕ} [NeZero n] {p δ : ℝ} {μ : Measure (Mask n)} [IsProbabilityMeasure μ]

theorem freq_int (hμ : ErasureBound p μ) (S : Finset (Edge n)) :
    ∫ m, freq S m ∂μ ≤ p ^ S.card := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  unfold freq
  rw [integral_div, integral_finsetSum _ fun _ _ => Integrable.of_finite, div_le_iff₀ hn]
  refine (sum_le_sum fun x _ => (mono_bound hμ (copy S x)).trans_eq
    (congrArg (p ^ ·) (size S x))).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, card_univ, ZMod.card, mul_comm]

theorem freq_set (μ : Measure (Mask n)) [IsProbabilityMeasure μ] (p : ℝ) (hp : 0 < p)
    (S : Finset (Edge n)) (B : Set (Mask n)) :
    ∫ m in B, freq S m ∂μ ≤ μ.real B * (3 * p ^ S.card) + μ.real (hit p S) := by
  have hi : MeasurableSet (hit p S) := (Set.toFinite _).measurableSet
  have he (m) : freq S m ≤ 3 * p ^ S.card + (hit p S).indicator (fun _ => (1:ℝ)) m := by
    by_cases h : m ∈ hit p S
    · rw [Set.indicator_of_mem h]
      exact le_add_of_nonneg_of_le (by positivity) (freq_one S m)
    · rw [Set.indicator_of_notMem h, add_zero]
      exact (lt_of_not_ge h).le
  refine (integral_mono (μ := μ.restrict B) Integrable.of_finite Integrable.of_finite he).trans ?_
  rw [integral_add Integrable.of_finite Integrable.of_finite, setIntegral_const, smul_eq_mul]
  refine add_le_add le_rfl ?_
  rw [integral_indicator_const _ hi, smul_eq_mul, mul_one, measureReal_restrict_apply hi]
  exact measureReal_mono Set.inter_subset_left

theorem freq_bound (hp : 0 < p) (hp1 : p ≤ 1) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, ∀ [NeZero n], n₀ ≤ n →
      ∀ (μ : Measure (Mask n)) [IsProbabilityMeasure μ], ErasureBound p μ →
      ∀ B : Set (Mask n), δ ≤ μ.real B → ∀ S : Finset (Edge n),
        ∫ m in B, freq S m ∂μ ≤ μ.real B * (4 * p) ^ S.card := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < δ * p ^ k) (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge ((k:ℝ) * (r * k) / p ^ k)
  refine ⟨n₀, fun n _ hn μ _ hμ B hB S => ?_⟩
  rcases le_or_gt k S.card with h|h
  · refine (setIntegral_le_integral Integrable.of_finite (.of_forall fun m => ?_)).trans
      ((freq_int hμ S).trans ?_)
    · exact div_nonneg (sum_nonneg fun _ _ => monomial_nonneg _ _) (Nat.cast_nonneg _)
    have hsmall : (1/4:ℝ)^S.card ≤ μ.real B :=
      ((pow_le_pow_left₀ (by norm_num) (by norm_num : (1/4:ℝ) ≤ 1/2) _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)).trans (hk.le.trans hB)
    exact le_trans (le_of_eq (show p ^ S.card = (1/4:ℝ) ^ S.card * (4*p)^S.card by
      rw [← mul_pow]; ring_nf)) (mul_le_mul_of_nonneg_right hsmall (by positivity))
  rcases S.eq_empty_or_nonempty with rfl | hs
  · refine (integral_mono (μ := μ.restrict B) Integrable.of_finite Integrable.of_finite
      (freq_one ∅)).trans ?_
    simp
  have hpk : p ^ k ≤ p ^ S.card := pow_le_pow_of_le_one hp.le hp1 h.le
  have hsize : (S.card:ℝ) * (r * S.card) ≤ n * p ^ S.card := by
    have h0 := (div_le_iff₀ (pow_pos hp k)).mp hn₀
    calc _ ≤ (k:ℝ) * (r * k) := by gcongr
      _ ≤ _ := h0.trans (by gcongr)
  have hh := (hit_le hp hμ S r hsize).trans (hr.le.trans
    (mul_le_mul hB hpk (by positivity) (by positivity)))
  have h4 : (4:ℝ) ≤ 4 ^ S.card := le_self_pow₀ (by norm_num) hs.card_pos.ne'
  refine (freq_set μ p hp S B).trans ?_
  rw [mul_pow]
  linarith only [hh, mul_le_mul_of_nonneg_left h4 (show 0 ≤ μ.real B * p ^ S.card by positivity)]

end BoseGas2D.Gas.Sparse
