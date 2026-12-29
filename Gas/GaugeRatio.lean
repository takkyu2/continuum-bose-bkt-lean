module

public import Gas.GaugeScale
import BoseGas2D.Gas.GridUpperPair
import BoseGas2D.Gas.TiltLimit
import BoseGas2D.Gas.TiltLimitSum

/-! # Taking the ratio with the partition function, with constants uniform in the temperature -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Gauge

variable {v : ℝ → ℝ≥0∞} {L T b F ρ D : ℝ} {f : Plane → ℝ} {m n : ℕ}

lemma cancel (hρ : 0 < ρ) (hD : 0 < D) (hb : 0 ≤ b) {V X Z : ℝ≥0∞}
    (hv : 1 ≤ 4*V)
    (h : ENNReal.ofReal ρ * (V * (E F * X)) ≤
      2 * (2 * (ENNReal.ofReal (D*ρ^2) * Z) + (ENNReal.ofReal ρ)^2 * (4*E b*Z))) :
    X ≤ ENNReal.ofReal ((16*D+32) * ρ * Real.exp (b-F)) * Z := by
  let q := ENNReal.ofReal ρ
  have hq : q ≠ 0 := (ENNReal.ofReal_pos.mpr hρ).ne'
  have hF : E F ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have he : 1 ≤ E b := E_zero.ge.trans (E_le hb)
  have h1 : q * (E F * X) ≤
      4 * (2 * (2 * (ENNReal.ofReal D * q^2 * Z) + q^2 * (4*E b*Z))) := by
    rw [ENNReal.ofReal_mul hD.le,ENNReal.ofReal_pow hρ.le] at h
    calc _ ≤ 4*V*(q * (E F * X)) := le_mul_of_one_le_left' hv
      _ = 4 * (q * (V * (E F * X))) := by ring
      _ ≤ _ := mul_le_mul_right h _
  apply (ENNReal.mul_le_mul_iff_right hF (E_fin _)).mp
  apply (ENNReal.mul_le_mul_iff_right hq ENNReal.ofReal_ne_top).mp
  have heq : E F * ENNReal.ofReal ((16*D+32) * ρ * Real.exp (b-F)) =
      ((16*ENNReal.ofReal D+32) * q) * E b := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by norm_num),ENNReal.ofReal_mul (by norm_num)]
    change E F * (_ * E (b-F)) = _
    rw [mul_left_comm, ← E_add, add_sub_cancel]
    simp [q]
  rw [← mul_assoc (E F),heq]
  refine le_trans h1 ?_
  calc _ ≤ 4 * (2 * (2 * (ENNReal.ofReal D * q^2 * Z * E b) + q^2 * (4*E b*Z))) :=
        mul_le_mul_right (mul_le_mul_right (add_le_add (mul_le_mul_right
          (le_mul_of_one_le_right' he) _) le_rfl) _) _
    _ = _ := by ring

lemma eventual_small (T : ℝ) (m n : ℕ) :
    ∀ᶠ p : ℕ in atTop, 1/T/2^(p+1) * ((n:ℝ)^2*m) ≤ 1/2 := by
  have h := (TiltLimit.tendsto_stepH (1/T)).mul_const ((n:ℝ)^2*m)
  rw [zero_mul] at h
  exact h.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))

theorem eventual_trace (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hf : ContDiff ℝ 3 f) (hp : ∀ x u, f (x + period L u) = f x) (hb : 0 ≤ b)
    (hc : fieldTrace v L T m n (fun X => ∑ i, ‖fderiv ℝ f (X i)‖ ^ 2) ≤
      Real.exp b * fieldTrace v L T m n 0) :
    ∀ᶠ p : ℕ in atTop, tiltTrace L (1/T/2^(p+1)) n (2^p-1) (energy v L m) f ≤
      4*E b * gridPart v L T m (2^(p+1)-1) n := by
  obtain ⟨hz,p₁,h₁⟩ := GridUpper.exists_fieldTrace_le_gridPart hv hL hT m n
  obtain ⟨p₂,h₂⟩ := tiltTrace_le_boseTrace hL (Slab.isPotential_energy (n := n) hv.measurable L m)
    hf hp (one_div_pos.mpr hT) hz
  filter_upwards [eventually_ge_atTop p₁,eventually_ge_atTop p₂] with p hp₁ hp₂
  refine (h₂ p hp₂).trans ?_
  have he : 1 ≤ Real.exp b := Real.one_le_exp hb
  let Z := fieldTrace v L T m n 0
  calc _ ≤ ENNReal.ofReal (2 * Real.exp b * Z) := by
          refine ENNReal.ofReal_le_ofReal ((add_le_add hc (le_mul_of_one_le_left hz.le he)).trans ?_)
          unfold Z
          exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_ofNat]
      refine le_trans (mul_le_mul_right (h₁ (p+1) (by omega)) _) ?_
      unfold E
      exact le_of_eq (by ring)

end BoseGas2D.Gas.Gauge
