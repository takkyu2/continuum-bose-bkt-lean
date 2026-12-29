module

public import Gas.TubeJoints

/-! # A common lower bound for packed chains and loops -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Tube
open LoopChain Bath Disk

variable {j k : ℕ} {ρ L h t B : ℝ} {x : Plane} {C X : Fin k → Plane}

def unitMass (t B : ℝ) := 1/4 * (bridge t * Real.exp (-(B*t)))

theorem unitMass_pos (ht : 0 < t) (B : ℝ) : 0 < unitMass t B :=
  mul_pos (by norm_num) (mul_pos (bridge_pos ht) (Real.exp_pos _))

theorem joint_weight (ρ : ℝ) (hh : 0 < h) (ht : 0 < t) (he : ((j:ℝ)+1)*h = t)
    (hp : Packed L t B C) (hf : Fits L C X) (Z : Fin k → Plane) (hz : ∀ i, ‖Z i-X i‖ ≤ 3)
    {A : Paths j k → ℝ≥0∞}
    (ha : ∀ v : Paths j k, (∀ i, v i 0 = X i) →
      (∏ i, legKernel (heat h) (v i) (fun _ => Z i)) ≤ A v) :
    ENNReal.ofReal ((bridge t * Real.exp (-(B*t)))^k) ≤
      ∫⁻ v, A v * boltz (E ρ L h 1) v ∂Measure.pi fun i => startLegs (X i) j := by
  have hb := bridge_pos ht
  have hm : Measurable fun w : Paths j k => ∏ i, tube t h (Z i) (w i) :=
    Finset.measurable_fun_prod _ fun i _ => (tube_meas _ _ _ _).comp (measurable_pi_apply i)
  rw [mul_pow,← Real.exp_nat_mul,mul_neg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hb.le]
  refine (mul_le_mul_left (many hh ht he X Z hz) _).trans ?_
  rw [← lintegral_mul_const _ hm]
  refine lintegral_mono_ae ((ae_pinned j X).mono fun v hv => ?_)
  by_cases hc : ∀ i, Confined (radius t) (v i)
  · have heq (i : Fin k) : tube t h (Z i) (v i) = legKernel (heat h) (v i) (fun _ => Z i) := by
      simp [tube,stay,hc i]
    simp only [heq]
    exact mul_le_mul' (ha v hv) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (neg_le_neg (pair_bound ρ hh he hp hf hv hc))))
  · push Not at hc
    obtain ⟨i,hi⟩ := hc
    have hz : tube t h (Z i) (v i) = 0 := by simp [tube,stay,hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,zero_mul]
    exact bot_le

theorem packed_weight (ρ : ℝ) (hL : 1 ≤ L) (hh : 0 < h) (ht : 0 < t)
    (he : ((j:ℝ)+1)*h = t) {C : Fin (k+1) → Plane} (h₀ : C 0 = x)
    (hp : Packed L t B C) {A : Paths j (k+1) → ℝ≥0∞} (hm : Measurable A)
    (ha : ∀ X, X 0 = x → Fits L C X → ∃ Z : Fin (k+1) → Plane,
      (∀ i, ‖Z i-X i‖ ≤ 3) ∧ ∀ v : Paths j (k+1), (∀ i, v i 0 = X i) →
        (∏ i, legKernel (heat h) (v i) (fun _ => Z i)) ≤ A v) :
    ENNReal.ofReal (unitMass t B ^ (k+1)) ≤
      ∫⁻ v, A v * boltz (E ρ L h 1) v ∂Measure.pi (marked x L j) := by
  have hb := bridge_pos ht
  have hF : Measurable fun v => A v * boltz (E ρ L h 1) v :=
    hm.mul (measurable_boltz (measurable_legEnergy (measurable_disk ρ) L h 1 j))
  rw [unitMass,mul_pow,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num)]
  refine joint_floor hL h₀ hF (by positivity) fun X hx hf => ?_
  obtain ⟨Z,hz,ha⟩ := ha X hx hf
  exact joint_weight ρ hh ht he hp hf Z hz ha

end BoseGas2D.Gas.Tube
