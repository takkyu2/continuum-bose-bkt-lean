module

public import Bulk.CabinSpec

/-! # Confinement and one-point domination survive normalization -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cabin
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)
open BoseGas2D.Gas (pairSum)
open Basin (fac fac_fin)
variable {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}


lemma density_meas (hv : Measurable v) (L h : ℝ) (l : ℕ) (E : Paths m j) (n : ℕ) :
    Measurable (fun P : Paths n j => fac (-cost v L h l E P)) :=
  ((cost_meas hv L h l E n).neg.exp).ennreal_ofReal

lemma kernel_inside (ha : a+1 = (k+1)*(j+1)) (hv : Measurable v) (L h r : ℝ)
    (l : ℕ) (E : Paths m j) (x y : Space) :
    ∀ᵐ P ∂kernel ha v L h r l E x y, Inside L r x P := by
  refine Measure.ae_smul_measure ?_ _
  rw [ae_withDensity_iff (density_meas hv L h l E (k+1))]
  filter_upwards [room_ae ha L h r x y] with P hP _
  exact hP

def inflation (s C A H : ℝ) := 8 / reward s C A H

lemma inflation_pos (s C A H : ℝ) : 0 < inflation s C A H :=
  div_pos (by norm_num) (reward_pos ..)

lemma Fit.smooth (f : Fit ha v C R L h r s A H)
    (e : Link L h r s H (k+1) E x y) (l : ℕ) :
    Smooth L h (inflation s C A H) x y (kernel ha v L h r l E x y) := by
  have ht := duration_pos f.step a
  have hp : 0 < duration h a/2 := by positivity
  have hs := room_smooth ha f.step hp (lt_of_le_of_lt (by gcongr;linarith) f.box) le_rfl r x y
  have hu : ENNReal.ofReal (crest (duration h a/2)) ≤
      lump ha v L h r l E x y * ENNReal.ofReal (inflation s C A H) := by
    refine le_trans ?_ (mul_le_mul_left (f.bound e l) _)
    rw [← ENNReal.ofReal_mul (mul_nonneg (reward_pos ..).le (crest_pos ht).le)]
    apply ENNReal.ofReal_le_ofReal
    refine (half_crest ht).trans (le_of_eq ?_)
    have := reward_pos s C A H
    unfold inflation;field_simp
  intro i u t' ht' z
  have hm : Measurable (fun P : Paths (k+1) j => hop L t' (P i u) z) := by fun_prop
  rw [kernel,lintegral_smul_measure,smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ (density_meas f.meas _ _ _ _ _) hm]
  apply (ENNReal.mul_le_mul_iff_right (f.pos e l).ne' (f.fin l E x y)).mp
  rw [← mul_assoc,ENNReal.mul_inv_cancel (f.pos e l).ne' (f.fin l E x y),one_mul,← mul_assoc]
  refine (lintegral_mono (fun P => mul_le_of_le_one_left' (cheap v L f.step l E P))).trans ?_
  exact (hs i u t' ht' z).trans (mul_le_mul_left hu _)

end Bulk.Cabin
