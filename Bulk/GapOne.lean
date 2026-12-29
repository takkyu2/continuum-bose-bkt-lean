module

public import Bulk.GapTime
public import Bulk.Pair
public import Bulk.ChoiceTorus

/-! # One leg accounts for a possible contact -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gap

open MeasureTheory Set Classical DefectBound
open scoped ENNReal
open Unfold
variable {v : Space → ℝ≥0∞} {L h s t u ζ δ B ρ : ℝ} {m n j : ℕ} {a a' z z' : Space}


def fee (v : Space → ℝ≥0∞) (L s t u ζ : ℝ) (a z x y : Space) :=
  if ‖y-a‖ ≤ 10*s ∧ far t u ζ a z y then pairValue v L (y-x) else 0

lemma meas_fee {Ω : Type*} [MeasurableSpace Ω] (hv : Measurable v)
    (L s t u ζ : ℝ) (a z : Space) {x y : Ω → Space} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun b => fee v L s t u ζ a z (x b) (y b) := by
  refine Measurable.ite ?_ ((measurable_pairValue hv L).comp (hy.sub hx)) measurable_const
  have hm : MeasurableSet {b | far t u ζ a z (y b)} := by
    by_cases h : t ≤ u
    · simp only [far,if_pos h]
      exact measurableSet_le measurable_const (by fun_prop)
    · simp only [far,if_neg h]
      exact measurableSet_le measurable_const (by fun_prop)
  exact (measurableSet_le (show Measurable fun b => ‖y b-a‖ by fun_prop)
    (measurable_const (a:=10*s))).inter hm

lemma one (hv : IsRepulsive v) (hL : 20*s < L) (hs : 0 < s)
    (ht : 0 < t) (hu : 0 < u) (hB : 1 ≤ B) (hd : s^2/B ≤ t+u)
    (ha : ‖z-a‖ ≤ 6*s) (hz : 0 < ζ) (x : Space) :
    (∫⁻ y, ENNReal.ofReal (heat t (y-a)) * ENNReal.ofReal (heat u (z-y)) *
        fee v L s t u ζ a z x y) ≤
      ENNReal.ofReal (scale B ζ * rate t u * strength v * heat (t+u) (z-a)) := by
  let b := a - WithLp.toLp 2 (fun _ : Fin 3 => 10*s)
  have hL0 : 0 < L := by linarith
  have hr : 0 ≤ rate t u := by unfold rate; positivity
  have hK : 0 ≤ scale B ζ := by unfold scale; positivity
  have hH := Unfold.heat_nonneg (add_pos ht hu) (z-a)
  rw [mul_right_comm _ (strength v), ENNReal.ofReal_mul (by positivity),← pair_integral hv hL0 (x-b),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_indicator (measurableSet_cell L),
    ← lintegral_add_left_eq_self _ b]
  refine lintegral_mono fun y => ?_
  by_cases he : ‖b+y-a‖ ≤ 10*s ∧ far t u ζ a z (b+y)
  · have hc : y ∈ cell L := by
      intro i
      have hi := (PiLp.norm_apply_le (b+y-a) i).trans he.1
      simp only [b,PiLp.sub_apply,PiLp.add_apply,PiLp.toLp_apply,Real.norm_eq_abs,abs_le] at hi
      exact ⟨by linarith,by linarith⟩
    rw [fee,if_pos he,indicator_of_mem hc,show y-(x-b) = b+y-x by abel,
      ← ENNReal.ofReal_mul (Unfold.heat_nonneg ht _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (bound ht hu hs hB hd ha hz he.2)) _
  · rw [fee,if_neg he,mul_zero]
    exact zero_le

def toll (v : Space → ℝ≥0∞) (L s h ζ : ℝ) (a z : Space)
    (i : Fin (j+1)) (x y : Space) :=
  fee v L s ((i:ℕ)*h) (((j+1:ℝ)-(i:ℕ))*h) ζ a z x y

lemma one_bound (hv : IsRepulsive v) (hL : 20*s < L) (hs : 0 < s)
    (hh : 0 < h) (hB : 1 ≤ B) (hd : s^2/B ≤ (j+1:ℝ)*h)
    (ha : ‖z-a‖ ≤ 6*s) (hz : 0 < ζ) (i : Fin (j+1)) (x : Space) :
    armIntegral h a z (fun w : Fin (j+1) → Space => toll v L s h ζ a z i x (w i)) ≤
      ENNReal.ofReal (scale B ζ * clock h i * strength v * heat ((j+1:ℝ)*h) (z-a)) := by
  cases i using Fin.cases with
  | zero =>
    refine le_trans (armIntegral_mono (g:=fun _ : Fin (j+1) → Space => 0) ?_) ?_
    · filter_upwards [ae_startLegs a j] with w hw
      have hz' : ¬ ζ/4 ≤ 0 := not_le.mpr (by positivity)
      simp [toll,fee,far,hw,hz',show 0 ≤ (j+1:ℝ)*h by positivity]
    rw [armIntegral_const hh,mul_zero]; exact zero_le
  | succ i =>
    have hm : Measurable (toll v L s h ζ a z i.succ x) :=
      meas_fee (x:=fun _ => x) (y:=id) hv.measurable _ _ _ _ _ a z measurable_const measurable_id
    rw [armIntegral_apply hh a z hm i]
    have ht : 0 < ((i:ℕ)+1:ℝ)*h := by positivity
    have hu : 0 < ((j:ℝ)-(i:ℕ))*h := mul_pos (sub_pos.mpr (by exact_mod_cast i.isLt)) hh
    have ht' : ((i:ℕ)+1:ℝ)*h+((j:ℝ)-(i:ℕ))*h = (j+1:ℝ)*h := by ring
    have hb := one hv hL hs ht hu hB (by rwa [ht']) ha hz x
    rw [ht'] at hb
    simp only [clock,Fin.cases_succ,toll,Fin.val_succ,Nat.cast_add_one,
      show (j+1:ℝ)-((i:ℕ)+1:ℝ)=(j:ℝ)-(i:ℕ) by ring]
    exact hb

end Bulk.Gap
