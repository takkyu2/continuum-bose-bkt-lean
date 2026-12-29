module

public import Gas.CycleInsert
public import Gas.HarmonicLoss

/-! # A finite renewal criterion strictly above the full canonical density -/

public section
noncomputable section
open Filter Topology
namespace BoseGas2D.Gas.Disk
variable {ρ T S R : ℝ}

lemma base_scale {k : ℕ} (hρ : 0 < ρ) (hT : 0 < T) (hk : 1 ≤ k) :
    Real.exp (-(Real.pi/T))^k / k - k * Real.exp (-(Real.pi/T))^k / (ρ*T) ≤
      4*Real.pi/T * cycleBase ρ T 1 k := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [← Real.exp_nat_mul,cycleBase,
    show -((k:ℝ)^2/ρ + k*1*Real.pi)/T = k * (-(Real.pi/T)) + -((k:ℝ)^2/(ρ*T)) by ring,
    Real.exp_add]
  have he := Real.add_one_le_exp (-((k:ℝ)^2/(ρ*T)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
      (by positivity)) (by positivity))
  exact le_of_eq (by field_simp; ring)

lemma base_increase {k : ℕ} (hρ : 0 < ρ) (hT : 0 < T) (h : T ≤ S)
    (hR : 0 < R) (hk : 1 ≤ k) : cycleBase ρ T R k ≤ cycleBase ρ S R k := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have hS : 0 < S := hT.trans_le h
  unfold cycleBase
  rw [neg_div,neg_div]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity) (by positivity)
  · exact (inv_anti₀ (by positivity) (by gcongr))
  · gcongr

lemma strict_base (hρ : 0 < ρ) (hT : 0 < T)
    (h : 4*Real.pi*ρ/T < Real.log (T/Real.pi) - T/(Real.pi^2*ρ)) :
    ∃ B : ℕ, ρ < ∑ k ∈ Finset.Icc 1 B, cycleBase ρ T 1 k := by
  obtain ⟨B,hB⟩ := mass_piece hρ hT h
  refine ⟨B,lt_of_mul_lt_mul_left ?_ (by positivity : 0 ≤ 4*Real.pi/T)⟩
  rw [Finset.mul_sum,div_mul_eq_mul_div]
  exact hB.trans_le (Finset.sum_le_sum fun k hk => base_scale hρ hT (Finset.mem_Icc.mp hk).1)

lemma strict_near {B : ℕ}
    (h : ρ < ∑ k ∈ Finset.Icc 1 B, cycleBase ρ T 1 k) :
    ∃ r : ℝ, 0 < r ∧ (1+r)*ρ <
      ∑ k ∈ Finset.Icc 1 B, cycleBase ρ T (1+r) k * Real.exp (-r * k) := by
  let f (r : ℝ) := (∑ k ∈ Finset.Icc 1 B, cycleBase ρ T (1+r) k * Real.exp (-r*k)) - (1+r)*ρ
  have hc : Continuous f := by unfold f cycleBase; fun_prop
  have hz : 0 < f 0 := by simpa [f] using sub_pos.mpr h
  obtain ⟨r,hr,hr'⟩ := (hc.continuousAt.tendsto.eventually_const_lt hz).exists_gt
  exact ⟨r,hr,sub_pos.mp hr'⟩

end BoseGas2D.Gas.Disk
