module

public import Gas.HighPower

/-! # Conditioning and random translation at polynomially small event mass -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sparse

open MeasureTheory Finset Planar Rates Filter
open scoped ENNReal
variable {n : ℕ} [NeZero n] {p : ℝ}

theorem erasure_mono {q : ℝ} {μ : Measure (Mask n)} (hq : 0 ≤ q) (h : q ≤ p)
    (hμ : ErasureBound q μ) : ErasureBound p μ := fun S =>
  (hμ S).trans (pow_le_pow_left₀ hq h _)

theorem freq_poly (hp : 0 < p) (hp1 : p < 1) (e : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∀ (μ : Measure (Mask n)) [IsProbabilityMeasure μ], ErasureBound (p^(4*e+1)) μ →
      ∀ B : Set (Mask n), step n^e ≤ μ.real B → ∀ S : Finset (Edge n),
        ∫ m in B, freq S m ∂μ ≤ μ.real B * (4 * p) ^ S.card := by
  filter_upwards [levels hp hp1 e] with n hx _ μ _ hμ B hB S
  obtain ⟨k,r,hk,hr,hsize⟩ := hx
  have hμ' : ErasureBound p μ :=
    erasure_mono (by positivity) (pow_le_of_le_one hp.le hp1.le (by omega)) hμ
  rcases le_or_gt k S.card with h|h
  · refine (setIntegral_le_integral Integrable.of_finite (.of_forall fun m => ?_)).trans
      ((freq_int hμ S).trans ?_)
    · exact div_nonneg (sum_nonneg fun _ _ => monomial_nonneg _ _) (Nat.cast_nonneg _)
    have hs : (p^(4*e))^S.card ≤ μ.real B :=
      (pow_le_pow_of_le_one (by positivity) (pow_le_one₀ hp.le hp1.le) h).trans (hk.trans hB)
    rw [pow_succ,mul_pow]
    exact mul_le_mul hs (pow_le_pow_left₀ hp.le (by linarith : p ≤ 4*p) _) (by positivity)
      measureReal_nonneg
  rcases S.eq_empty_or_nonempty with rfl | hs
  · refine (integral_mono (μ := μ.restrict B) Integrable.of_finite Integrable.of_finite
      (freq_one ∅)).trans ?_
    simp
  have hpk : p ^ k ≤ p ^ S.card := pow_le_pow_of_le_one hp.le hp1.le h.le
  have hj : (S.card:ℝ) * (r * S.card) ≤ n * p ^ S.card := by
    calc _ ≤ (k:ℝ) * (r * k) := by gcongr
      _ ≤ _ := hsize.trans (by gcongr)
  have hh := (hit_le hp hμ' S r hj).trans (hr.trans
    (mul_le_mul hB hpk (by positivity) measureReal_nonneg))
  have h4 : (4:ℝ) ≤ 4 ^ S.card := le_self_pow₀ (by norm_num) hs.card_pos.ne'
  refine (freq_set μ p hp S B).trans ?_
  rw [mul_pow]
  linarith only [hh, mul_le_mul_of_nonneg_left h4 (show 0 ≤ μ.real B * p ^ S.card by positivity)]

end BoseGas2D.Gas.Sparse
