module

public import Bulk.CutIntegral

/-! # Two probes of the normalized tagged length -/

@[expose] public section
noncomputable section
namespace Bulk.Half

lemma power_slope {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) (k : ℕ) :
    y^k - x^k ≤ k * (y-x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have ha := mul_le_of_le_one_right (sub_nonneg.mpr (pow_le_pow_left₀ hx h k)) hy
    have hb := mul_le_of_le_one_left (sub_nonneg.mpr h) (pow_le_one₀ (n:=k) hx (h.trans hy))
    linarith

def powerTest (k : ℕ) (x : ℝ) := (k:ℝ)⁻¹ * x^k

lemma power_probe {k : ℕ} (hk : 0 < k) : Probe (powerTest k) := by
  have hp : (0:ℝ) < k := by positivity
  refine ⟨by simp [powerTest,zero_pow hk.ne'],?_⟩
  intro x y hx h hy
  simp only [powerTest,← mul_sub]
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ hx h k)),
    (inv_mul_le_iff₀ hp).mpr (power_slope hx h hy k)⟩

lemma power_convex (k : ℕ) :
    ConvexOn ℝ (Set.Icc 0 1) (fun t => t * powerTest k t) := by
  have h := (convexOn_pow (𝕜:=ℝ) (k+1)).subset
    (show Set.Icc (0:ℝ) 1 ⊆ Set.Ici 0 from Set.Icc_subset_Ici_self) (convex_Icc _ _)
  simp only [powerTest,mul_left_comm _ (k:ℝ)⁻¹,← pow_succ']
  exact h.smul (by positivity : 0 ≤ (k:ℝ)⁻¹)

lemma power_integral (k : ℕ) :
    (∫ t in (0:ℝ)..1, powerTest k t) = (k:ℝ)⁻¹ * (1/(k+1)) := by
  simp [powerTest,intervalIntegral.integral_const_mul,integral_pow]

def excess (z x : ℝ) := max 0 (x-z)

lemma excess_probe {z : ℝ} (hz : 0 ≤ z) : Probe (excess z) := by
  refine ⟨by simp [excess,hz],?_⟩
  intro x y hx h hy
  unfold excess
  constructor
  · exact sub_nonneg.mpr (max_le_max le_rfl (sub_le_sub_right h _))
  rw [sub_le_iff_le_add]
  exact max_le (add_nonneg (sub_nonneg.mpr h) (le_max_left _ _))
    (by linarith [le_max_right (0:ℝ) (x-z)])

lemma excess_convex (z : ℝ) :
    ConvexOn ℝ (Set.Icc 0 1) (fun t => t * excess z t) := by
  have hs := convex_Icc (𝕜:=ℝ) (0:ℝ) 1
  have hc : ConvexOn ℝ (Set.Icc 0 1) (excess z) :=
    (convexOn_const 0 hs).sup ((convexOn_id hs).sub (concaveOn_const z hs))
  refine ⟨hs,?_⟩
  intro x hx y hy a b ha hb hab
  have h := hc.2 hx hy ha hb hab
  simp only [smul_eq_mul] at *
  have hm : 0 ≤ (x-y)*(excess z x-excess z y) := by
    rcases le_total x y with h'|h'
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h')
        (sub_nonpos.mpr (max_le_max le_rfl (sub_le_sub_right h' _)))
    exact mul_nonneg (sub_nonneg.mpr h')
      (sub_nonneg.mpr (max_le_max le_rfl (sub_le_sub_right h' _)))
  have h₀ : 0 ≤ a*x+b*y := add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
  refine (mul_le_mul_of_nonneg_left h h₀).trans ?_
  linear_combination (a * (x * excess z x) + b * (y * excess z y)) * hab +
    a * b * hm

lemma excess_integral {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (∫ t in (0:ℝ)..1, excess z t) = (1-z)^2/2 := by
  have hc : Continuous (excess z) := by unfold excess; fun_prop
  have h₁ : (∫ t in (0:ℝ)..z, excess z t) = ∫ _ in (0:ℝ)..z, (0:ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hz] at ht
    exact max_eq_left (sub_nonpos.mpr ht.2)
  have h₂ : (∫ t in z..1, excess z t) = ∫ t in z..1, (t-z) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hz'] at ht
    exact max_eq_right (sub_nonneg.mpr ht.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 z) (hc.intervalIntegrable z 1),h₁,h₂,
    intervalIntegral.integral_sub ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),integral_id,
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  ring

end Bulk.Half
