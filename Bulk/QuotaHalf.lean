module

public import Bulk.QuotaTrace

/-! # Converting an expectation bound into a fixed deterministic number of trials -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical BoseGas2D.Gas.Block BoseGas2D.Gas.Cut
open scoped ENNReal

variable {z : Space} {u v J r s t : ℕ} {f : ℝ → ℝ}
    {G E : Type} [Group G] [Countable G] [MeasurableSpace E]
    {act : G → E → E} {ω : G → ℝ} {μ ν : Measure E} {c : ℝ≥0∞}
    {K M R H Q D V : E → E → ℝ≥0∞} {P Y : ℕ → E → E → ℝ≥0∞}

def halfPay (t : ℕ) (f : ℝ → ℝ) (x : ℝ) := (t:ℝ)/2 + (t:ℝ)/2 * f x

lemma half_test (hf : Cost z (((t+1)/2)*u) f) :
    Quota z u t (halfPay t f) := by
  obtain ⟨H,hH,h⟩ := hf.cap
  refine ⟨measurable_const.add (measurable_const.mul hf.meas),
    fun x => add_nonneg (by positivity) (mul_nonneg (by positivity) (hf.nn x)),
    ⟨(t:ℝ)/2+(t:ℝ)/2*H,by positivity,
      fun x => add_le_add le_rfl (mul_le_mul_of_nonneg_left (h x) (by positivity))⟩,?_⟩
  intro i hi x
  rw [show halfPay t f = (fun x => (t:ℝ)/2 + (t:ℝ)/2 * f x) by rfl,fan_affine]
  by_cases he : i < (t+1)/2
  · have hle : 2*(i:ℝ) ≤ t := by exact_mod_cast (show 2*i ≤ t by omega)
    exact (show (i:ℝ) ≤ t/2 by linarith).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (fan_floor hf.nn _ _ _)))
  have hj : ((t+1)/2)*u ≤ i*u := Nat.mul_le_mul_right _ (le_of_not_gt he)
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hj
  rw [hn,add_comm (((t+1)/2)*u),fan_add]
  have hle : (i:ℝ) ≤ t := by exact_mod_cast hi
  linarith only [hle,mul_le_mul_of_nonneg_left (fan_floor hf.floor z n x) (Nat.cast_nonneg t)]

lemma half_recover {Z X : ℝ≥0∞} (ht : 1 ≤ t) (hZ : Z ≠ ∞)
    (h : (t:ℝ≥0∞) * (ENNReal.ofReal (3/4:ℝ) * Z) ≤
      ENNReal.ofReal ((t:ℝ)/2) * Z + ENNReal.ofReal ((t:ℝ)/2) * X) :
    ENNReal.ofReal (1/2:ℝ) * Z ≤ X := by
  have hp : 0 < (t:ℝ)/2 := by positivity
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=(t:ℝ)/2)) hZ)]
  refine le_trans (le_of_eq ?_) h
  rw [← mul_assoc,← add_mul,← mul_assoc,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hp.le,← ENNReal.ofReal_add hp.le (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

lemma half_total (hF : IsFold act μ ν c) (hk : IsInvariantKernel act K)
    (h : ∀ x, 0 ≤ f x) (t : ℕ) (ω : G → ℝ) :
    (∫⁻ A, ∑' g, K A (act g A) * ENNReal.ofReal (halfPay t f (ω g)) ∂ν) =
      ENNReal.ofReal ((t:ℝ)/2) * (∫⁻ A, mass act K A A ∂ν) +
      ENNReal.ofReal ((t:ℝ)/2) * (∫⁻ A, ∑' g, K A (act g A) * ENNReal.ofReal (f (ω g)) ∂ν) := by
  have hm : Measurable (fun A => mass act K A A) :=
    (measurable_mass hF hk).comp (measurable_id.prodMk measurable_id)
  have hp : 0 ≤ (t:ℝ)/2 := by positivity
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (hm.const_mul _)]
  refine lintegral_congr fun A => ?_
  rw [mass,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
  refine tsum_congr fun g => ?_
  rw [halfPay,ENNReal.ofReal_add hp (mul_nonneg hp (h _)),ENNReal.ofReal_mul hp]
  ring

end Bulk.Roll
