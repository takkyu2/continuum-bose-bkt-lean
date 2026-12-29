module

public import Bulk.CutBias

/-! # A uniform Riemann-sum estimate for the local reference law -/

@[expose] public section
noncomputable section
open Finset
namespace Bulk.Half

variable {f : ℝ → ℝ} {d : ℕ}

lemma Probe.monotone (hf : Probe f) : MonotoneOn f (Set.Icc 0 1) := by
  intro x hx y hy h
  exact sub_nonneg.mp (hf.slope hx.1 h hy.2).1

lemma Probe.nonnegative (hf : Probe f) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    0 ≤ f x := by
  simpa [hf.zero] using (hf.slope (x:=0) le_rfl hx hy).1

lemma Probe.integral_nonneg (hf : Probe f) : 0 ≤ ∫ x in (0:ℝ)..1, f x := by
  exact intervalIntegral.integral_nonneg zero_le_one fun x hx => hf.nonnegative hx.1 hx.2

lemma Probe.bound (hf : Probe f) (hd : 0 < d) :
    (d:ℝ) * suffix f d 1 ≤ d * (∫ x in (0:ℝ)..1, f x) + 1 := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hm : MonotoneOn (fun x : ℝ => f (x/d)) (Set.Icc 0 (0 + d)) := by
    rw [zero_add]
    intro x hx y hy h
    exact sub_nonneg.mp (hf.slope (div_nonneg hx.1 hp.le)
      (div_le_div_of_nonneg_right h hp.le) ((div_le_one hp).mpr hy.2)).1
  have hr := MonotoneOn.sum_le_integral (a:=d) hm
  simp only [zero_add,intervalIntegral.integral_comp_div f hp.ne',zero_div,div_self hp.ne',
    smul_eq_mul] at hr
  have hu := (hf.slope (x:=0) le_rfl zero_le_one le_rfl).2
  rw [hf.zero] at hu
  have he : (∑ l ∈ Ico 1 (d+1), f (l/d)) = ∑ l ∈ range d, f (l/d) + f 1 := by
    rw [sum_Ico_succ_top hd,← Nat.Ico_zero_eq_range,
      sum_eq_sum_Ico_succ_bot hd]
    simp [hf.zero,div_self hp.ne']
  rw [suffix,Nat.cast_one,add_sub_cancel_right,mul_div_cancel₀ _ hp.ne',he]
  linarith

end Bulk.Half
