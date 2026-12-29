module

public import Bulk.RotorPremium
public import Bulk.RotorFee

/-! # Most weight retains the sum of the trial counts across all spatial groups -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open Finset Classical RelayShift
open MeasureTheory Bulk.Cubic Bulk.FlagMix
open scoped ENNReal

lemma powered {I : Type} [Fintype I] {w f : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) {δ : ℝ} (hd : δ ≤ 1)
    (h : (1-δ)^4 * ∑ i, w i ≤ ∑ i, w i * f i) (b : ℕ) :
    (1-4*b*δ) * ∑ i, w i ≤ ∑ i, w i * f i ^ b := by
  have h1 : (1-4*δ) * ∑ i, w i ≤ ∑ i, w i * f i := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun i _ => hw i)) h
    have ht := one_add_mul_le_pow (a:=-δ) (by linarith) 4
    push_cast at ht
    rw [sub_eq_add_neg]
    linarith
  have h2 : ∑ i, (w i + (b:ℝ)*(w i*f i-w i)) ≤ ∑ i, w i * f i ^ b := by
    refine sum_le_sum fun i _ => ?_
    have ht := one_add_mul_le_pow (a:=f i-1) (by linarith [hf i]) b
    rw [show 1+(f i-1) = f i by ring] at ht
    linarith only [mul_le_mul_of_nonneg_left ht (hw i)]
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib] at h2
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg b : 0 ≤ (b:ℝ))]) h2

def Protected (k : ℕ) [NeZero k] (M : ℕ) (p q δ : ℝ) : Prop :=
  ∀ w : Finset (Vertex k) → ℝ≥0∞, ∑ F, w F ≠ ⊤ →
    (∀ U : Finset (Vertex k), ∑ F with U ⊆ F, w F ≤ ENNReal.ofReal (q ^ U.card) * ∑ F, w F) →
    ∀ (z : Space) (l b : ℕ), 1-δ ≤ factor (k/6) l →
      ENNReal.ofReal (1-4*b*δ) * ∑ F, w F ≤
        ∑ F, w F * ENNReal.ofReal ((floorMass M l p (1-δ) z F)^b)

theorem mix :
    ∃ (M : ℕ) (p q : ℝ), 1 ≤ M ∧ 0 < p ∧ p < 1 ∧ 0 < q ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ k₀ : ℕ, ∀ (k : ℕ) [NeZero k], k₀ ≤ k →
        Protected k M p q δ := by
  obtain ⟨M,p,hM,hp,hp1,H⟩ := premium
  refine ⟨M,p/2,(p/2)^4,hM,by positivity,by linarith,by positivity,fun δ hd hd1 => ?_⟩
  obtain ⟨k₀,hk₀⟩ := H δ hd hd1
  refine ⟨k₀,fun k _ hk w hw hrare z l b hu => ?_⟩
  rcases le_total 0 (1-4*b*δ) with h|h
  · refine ofReal_mul_sum_le hw h (powered (fun _ => ENNReal.toReal_nonneg)
      (floor_nn (by positivity) (sub_nonneg.mpr hd1) _ _ _) hd1 ?_ _)
    exact le_sum_worstMean (by positivity : 0 ≤ p/2) (by linarith) (by linarith : 2*(p/2) ≤ p)
      (fee M l (1-δ) z) (fun μ _ hμ => hk₀ k hk μ hμ z l hu)
      (fun F => ENNReal.toReal_nonneg) (fun U => toReal_rare (by positivity) hw U (hrare U))
  rw [ENNReal.ofReal_of_nonpos h,zero_mul]
  exact zero_le

end Bulk.Roll
