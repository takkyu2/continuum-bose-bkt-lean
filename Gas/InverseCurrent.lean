module

public import Gas.Budget
public import Gas.ShellPrice
public import BoseGas2D.Planar.Open
public import BoseGas2D.Planar.Currents

/-! # An inverse-number exponent for the open current with a small erasure rate -/

public section
open MeasureTheory Filter
namespace BoseGas2D.Planar

open Rates

lemma choose_factor {K x : ℝ} (hk : 0 < K) (hx : 0 < x) (hsmall : x ≤ 1/(2*K)) :
    Lr ^ (-(2*K / Real.log Lr * x)) ≤ 1-K*x := by
  have hl : 1 < Lr := by rw [Lr_eq]; norm_num
  have hp := Real.log_pos hl
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hl),
    show Real.log Lr * -(2*K / Real.log Lr * x) = -(2*K*x) by field_simp,
    Real.exp_neg]
  have h := Real.add_one_le_exp (2*K*x)
  rw [← one_div]
  refine (one_div_le_one_div_of_le (by positivity) h).trans ?_
  rw [div_le_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hsmall
  nlinarith [mul_nonneg (show 0 ≤ K*x by positivity) (sub_nonneg.mpr hsmall)]

theorem inverse_current :
    ∃ c W : ℝ, 0 < c ∧ 0 < W ∧ ∀ᶠ m : ℕ in atTop, ∀ (n : ℕ) [NeZero n], 2 ≤ n →
    ∀ (μ : Measure (Mask n)) [IsProbabilityMeasure μ], ErasureBound (step m ^ 10) μ →
      ∀ a b : Vertex n, c * (1 + (supDist a b : ℝ)) ^ (-(W * step m)) ≤
        ∫ u, currentAffinity m u a b ∂μ := by
  obtain ⟨Cf,hCf,hflow⟩ := exists_spread_flow
  obtain ⟨η,hη,hmarks⟩ := scaled_marks
  have hC : 1 ≤ (Cf:ℝ) := by exact_mod_cast hCf
  have hC0 := one_pos.trans_le hC
  have hl : 1 < Lr := by rw [Lr_eq]; norm_num
  have hp := Real.log_pos hl
  let A := loadFactor Cf
  let K := 131072*A
  let W := 2*K / Real.log Lr
  let Q := (4*(512*(Cf:ℝ))+6)^2
  let c := 1 / (8*(Cf:ℝ))
  have hA : 0 < A := loadFactor_pos hC0
  have hK : 0 < K := by unfold K; positivity
  have hW : 0 < W := by unfold W; positivity
  have hQ : 0 < Q := by unfold Q; positivity
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,W,hc,hW,?_⟩
  filter_upwards [positive,below (show 0 < 1/(2*K) by positivity),
    below (show 0 < 1/W by positivity),below (show 0 < (1/1024)^2/A by positivity),
    vanishes (show 0<4 by decide) (show 0 < 2*c/(4096*Q) by positivity),
    scaled_budget hC0,hmarks,eventually_gt_atTop (0:ℕ)]
    with m hm hmk hmw hma hmq hbudget hcost hm0
  have : NeZero m := ⟨hm0.ne'⟩
  let t := 1-K*step m
  let δ := √(A*step m)
  have ht : 1/2 ≤ t := by
    rw [le_div_iff₀ (by positivity)] at hmk
    unfold t
    linarith
  have ht0 : 0 < t := by linarith
  have hd : 0 < δ := by unfold δ; positivity
  have hs : δ ≤ 1/1024 := Real.sqrt_le_iff.mpr ⟨by norm_num,
    (mul_comm _ _).le.trans ((le_div_iff₀ hA).mp hma)⟩
  have he : δ^2 = A*step m := Real.sq_sqrt (by positivity)
  have hq := quadratic_product hd hs ht (by rw [he]; unfold t K; linarith)
  have hα : 0 < W*step m := by positivity
  have hα1 : W*step m ≤ 1 := by rw [le_div_iff₀ hW] at hmw; linarith
  have hf : Lr ^ (-(W * step m)) ≤ t := choose_factor hK hm hmk
  have hlow : 2*c ≤ t * (2*(Cf:ℝ))^(-(W*step m)) := by
    have h := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 2*(Cf:ℝ) by linarith)
      (show -1 ≤ -(W*step m) by linarith)
    rw [Real.rpow_neg_one] at h
    have hy := mul_le_mul ht h (by positivity) ht0.le
    exact le_trans (by unfold c; field_simp; norm_num) hy
  intro n _ hn μ _ hμ a b
  have hv : 3/(4*(m:ℝ)) ≤ (√(step m))^2 := by
    rw [Real.sq_sqrt hm.le,step]
    have : (0:ℝ) < m := by exact_mod_cast hm0
    field_simp
    norm_num
  have hν := Currents.errorLaw_report (n := n) m hv
  have hb := measure_not_good_of_budget hd hC0 n hn _ _ η (step m ^ 4) μ _ (by positivity) hη
    (by positivity) (by rw [he]; exact hbudget) hμ hν
  have hh := open_core hα le_rfl hα1 ht0 hf hq hCf hflow (by positivity : 0 < step m ^ 4)
    (hmq.trans (div_le_div_of_nonneg_right hlow (by positivity))) hn hμ hν (hcost n hn) hb a b
  refine le_trans ?_ (Currents.le_integral_affinity μ hh)
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end BoseGas2D.Planar
