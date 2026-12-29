module

public import Gas.AnnulusProduct
public import Gas.Bundles

/-! # A constant phase loss at amplitude of order one over the square root of the number of scales -/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace BoseGas2D.Gas.RingTest
open Planar Currents Phase

variable {n M s : ℕ} [NeZero n] {p η a : ℝ}

open Classical in
def good (M s : ℕ) (x : Vertex n) (z : Edge n → ℝ) (a : ℝ) (m : Mask n) : Finset ℕ :=
  (range s).filter fun l => holds M z (keep (annulus l x) m) (1 - |a| ^ 2 / 8)

def credit (M s : ℕ) (x : Vertex n) (z : Edge n → ℝ) (a : ℝ) (m : Mask n) : ℝ :=
  (good M s x z a m).card * (|a| ^ 2 / 16)

theorem linear {q : ℝ} (hq : 0 ≤ q) (k : ℕ) (hk : k * q ≤ 1) :
    (1-q)^k ≤ 1 - k * (q/2) := by
  induction k with
  | zero => simp
  | succ i ih =>
    push_cast at hk ⊢
    have hi : i * q ≤ 1 := by linarith
    have h1 : 0 ≤ 1-q := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hq]
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right (ih hi) h1).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right hi hq]

theorem payment {x : Vertex n} {z : Edge n → ℝ} (ha : |a| ≤ 1/2) (hs : s * |a|^2 ≤ 1)
    (m : Mask n) (g : (Vertex n → ℤ) → ℝ) :
    Fintype.card (Coins n M) * credit M s x z a m ≤
      ∑ c : Coins n M, loss (lineSum z (current m c) - g (divergence (current m c))) := by
  classical
  let S := good M s x z a m
  have hq : 0 ≤ 1 - |a| ^ 2 / 8 := by nlinarith [abs_nonneg a]
  have hS : S.card ≤ s := by
    unfold S good
    exact (card_le_card (filter_subset _ _)).trans_eq (card_range s)
  have hh : S.card * (|a|^2 / 8) ≤ 1 := by
    linarith only [hs, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS)
      (sq_nonneg |a|),show (0:ℝ) ≤ 1 by norm_num]
  have ht := product (M := M) x z hq S m (fun _ hi => (mem_filter.mp hi).2)
    (fun d => wave (-g d)) (fun d => norm_wave _)
  have hu := ht.trans (mul_le_mul_of_nonneg_left (linear (by positivity) _ hh)
    (Nat.cast_nonneg _))
  rw [Complex.re_sum] at hu
  simp only [line] at hu
  simp only [loss,sub_eq_add_neg,wave_add,sum_add_distrib,sum_neg_distrib,sum_const,card_univ,
    nsmul_eq_mul,mul_one,credit]
  unfold S at hu
  linarith

variable [NeZero M]

theorem mask_le (m : Mask n) {W : (Edge n → UnitAddCircle) → ℂ} (hw : ∀ Y, ‖W Y‖ ≤ 1) :
    (maskMean M m W 0 0).re ≤ 1 := by
  have : ∀ e : Edge n, IsProbabilityMeasure (reportError M e (m e)) := fun e =>
    (turnLaw_lift M (m e)).1
  have : IsProbabilityMeasure (errorMeasure (reportError M) m) := by
    unfold errorMeasure; infer_instance
  refine (Complex.re_le_norm _).trans ((norm_integral_le_of_norm_le_const (C := 1)
    (Filter.Eventually.of_forall fun θ => ?_)).trans (by simp))
  rw [norm_mul,norm_char,one_mul]
  exact (norm_integral_le_of_norm_le_const (C := 1)
    (Filter.Eventually.of_forall fun _ => hw _)).trans (by simp)

open Classical in
theorem frequency (x : Vertex n) (z : Edge n → ℝ) (ha : |a| ≤ 1/2)
    {l : ℕ} (hs : Signal l x a (readField z))
    (hc : HasCost p (fun m => 1 - (maskMean M (keep (annulus l x) m)
      (probe (reportError M) η l x m) 0 0).re) (1/4))
    (μ : Measure (Mask n)) [IsProbabilityMeasure μ] (hμ : ErasureBound p μ) :
    1/2 ≤ ∫ m,
      if holds M z (keep (annulus l x) m) (1 - |a| ^ 2 / 8) then (1:ℝ) else 0 ∂μ := by
  classical
  have hb (m : Mask n) :
      1 - 2 * (1 - (maskMean M (keep (annulus l x) m)
        (probe (reportError M) η l x m) 0 0).re) ≤
      if holds M z (keep (annulus l x) m) (1 - |a| ^ 2 / 8) then (1:ℝ) else 0 := by
    split
    · have hh := mask_le (M := M) (keep (annulus l x) m)
        (W := probe (reportError M) η l x m) (fun _ => (norm_phaseTest _ _ _ _ _).le)
      linarith
    · next h =>
      have hh := detect_line _ ha h (W := probe (reportError M) η l x m)
        (measurable_phaseTest _ _ _ _) (fun _ => (norm_phaseTest _ _ _ _ _).le) (response hs m)
      linarith [(Complex.re_le_norm _).trans hh]
  have hi := integral_mono (μ := μ) .of_finite .of_finite hb
  rw [integral_sub .of_finite .of_finite,integral_const_mul,integral_const,probReal_univ,
    one_smul] at hi
  linarith [hc.integral_le hμ]

theorem payment_mean (x : Vertex n) (z : Edge n → ℝ) (ha : |a| ≤ 1/2)
    (hs : s * |a|^2 = 1/4)
    (hz : ∀ l < s, Signal l x a (readField z))
    (hc : ∀ l, HasCost p (fun m => 1 - (maskMean M (keep (annulus l x) m)
      (probe (reportError M) η l x m) 0 0).re) (1/4))
    (μ : Measure (Mask n)) [IsProbabilityMeasure μ] (hμ : ErasureBound p μ) :
    1/128 ≤ ∫ m, credit M s x z a m ∂μ := by
  classical
  have he (m : Mask n) : ((good M s x z a m).card : ℝ) =
      ∑ l ∈ range s, if holds M z (keep (annulus l x) m) (1 - |a| ^ 2 / 8)
        then (1:ℝ) else 0 := by
    rw [good,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [credit,he]
  rw [integral_mul_const,integral_finsetSum _ fun _ _ => .of_finite]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (sum_le_sum (fun l hl => frequency x z ha (hz _ (mem_range.mp hl)) (hc l) μ hμ)) (by positivity))
  rw [sum_const,card_range,nsmul_eq_mul]
  linarith

end BoseGas2D.Gas.RingTest
