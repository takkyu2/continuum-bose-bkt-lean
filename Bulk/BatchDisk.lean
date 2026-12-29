module

public import Gas.Bundles

/-! # Measurable prediction with arbitrary amplitudes in the unit disk -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Batch

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

lemma phase (c : ℂ) : (‖c‖:ℂ)*wave (best c) = c := by
  rw [← best_eq c,mul_assoc,← wave_add,neg_add_cancel,wave_zero,mul_one]

def wing (r : ℝ) : ℂ := r + Complex.I * (√(1-r^2):ℝ)

lemma norm_wing {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) : ‖wing r‖ = 1 := by
  have h : ‖wing r‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [wing,← pow_two,Real.sq_sqrt (show 0 ≤ 1-r^2 by nlinarith)]
  nlinarith [norm_nonneg (wing r)]

def lead (z : ℂ) := wave (best z) * wing ‖z‖

def trail (z : ℂ) := wave (best z) * star (wing ‖z‖)

lemma norm_lead {z : ℂ} (h : ‖z‖ ≤ 1) : ‖lead z‖ = 1 := by
  rw [lead,norm_mul,norm_wave,norm_wing (norm_nonneg _) h,one_mul]

lemma norm_trail {z : ℂ} (h : ‖z‖ ≤ 1) : ‖trail z‖ = 1 := by
  rw [trail,norm_mul,norm_wave,norm_star,norm_wing (norm_nonneg _) h,one_mul]

@[fun_prop] lemma meas_lead : Measurable lead := by unfold lead wing; fun_prop

@[fun_prop] lemma meas_trail : Measurable trail := by unfold trail wing; fun_prop

lemma split_disk (z : ℂ) : lead z + trail z = z + z := by
  have h : wing ‖z‖ + star (wing ‖z‖) = (‖z‖:ℂ)+(‖z‖:ℂ) := by
    simp [wing]; ring
  rw [lead,trail,← mul_add,h,mul_add,mul_comm (wave (best z)),phase]

end Bulk.Batch
