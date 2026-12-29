module

public import Mathlib

/-! # Estimating the quadratic self-interaction loss after summation -/

public section
noncomputable section
open Filter Topology
namespace BoseGas2D.Gas.Disk
variable {a x ρ T : ℝ}

lemma geometric_loss (ha : 0 < a) :
    Real.exp (-a) / (1 - Real.exp (-a)) ^ 2 ≤ 1 / a ^ 2 := by
  let u := Real.exp (a/2)
  have hu : 0 < u := Real.exp_pos _
  have he : Real.exp (-a) = (u^2)⁻¹ := by
    rw [Real.exp_neg,show u^2 = Real.exp a by
      unfold u; rw [sq,← Real.exp_add]; ring_nf]
  have hl := Real.self_le_sinh_iff.mpr (half_pos ha).le
  rw [Real.sinh_eq,Real.exp_neg] at hl
  change a/2 ≤ (u-u⁻¹)/2 at hl
  have hs : a ≤ u-u⁻¹ := by linarith
  have hs0 := ha.trans_le hs
  have h1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  rw [he] at h1 ⊢
  have h : 0 < 1 - (u^2)⁻¹ := by linarith
  calc
    _ = 1 / (u-u⁻¹)^2 := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by gcongr)

lemma log_piece (ha : 0 < a) : Real.log (1/a) ≤ -Real.log (1 - Real.exp (-a)) := by
  rw [one_div,Real.log_inv,neg_le_neg_iff]
  have hl := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  exact Real.log_le_log (by linarith) (by linarith [Real.add_one_le_exp (-a)])

lemma sum_piece (hx : 0 < x) (hx' : x < 1) (ρ T : ℝ) :
    Tendsto (fun B : ℕ => ∑ k ∈ Finset.Icc 1 B,
      (x ^ k / k - k * x ^ k / (ρ*T))) atTop
      (𝓝 (-Real.log (1-x) - x / (1-x)^2 / (ρ*T))) := by
  have hl := Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_pos hx] : |x| < 1)
  have hg := hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖x‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hx])
  have hg' : HasSum (fun k : ℕ => ((k+1:ℕ):ℝ) * x^(k+1)) (x/(1-x)^2) := by
    apply (hasSum_nat_add_iff (f := fun k : ℕ => (k:ℝ)*x^k) 1).mpr
    simpa using hg
  convert (hl.sub (hg'.div_const (ρ*T))).tendsto_sum_nat using 1
  ext B
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm 1]

lemma mass_piece (hρ : 0 < ρ) (hT : 0 < T)
    (h : 4*Real.pi*ρ/T < Real.log (T/Real.pi) - T/(Real.pi^2*ρ)) :
    ∃ B : ℕ, 4*Real.pi*ρ/T < ∑ k ∈ Finset.Icc 1 B,
      (Real.exp (-(Real.pi/T))^k / k - k * Real.exp (-(Real.pi/T))^k / (ρ*T)) := by
  have ha : 0 < Real.pi/T := by positivity
  have hs := sum_piece (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)) ρ T
  apply (hs.eventually_const_lt (h.trans_le ?_)).exists
  refine sub_le_sub ?_ ?_
  · simpa [one_div] using log_piece ha
  · exact (div_le_div_of_nonneg_right (geometric_loss ha)
      (by positivity : 0 ≤ ρ*T)).trans_eq (by field_simp)

end BoseGas2D.Gas.Disk
