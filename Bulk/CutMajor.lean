module

public import Bulk.BathBound
public import Bulk.FugacityHeat

/-! # Summable majorant for a logarithmically stretched cycle cutoff -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Clip
open MeasureTheory Filter Topology Fugacity
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {k j m n i B : ℕ} {L T h I D x y ε η q z : ℝ}
open Finset
variable {A C r t b a w : ℝ}

def Fits (C t : ℝ) (B : ℕ) : Prop := 4*t*B ≤ C + Real.log B

lemma within (hC : 0 ≤ C) (h : Fits C t B) (hk : 1 ≤ k) (hk' : k ≤ B) :
    t*k ≤ (C + 1 + Real.log k)/4 := by
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k:ℝ) ≤ B := by exact_mod_cast hk'
  have hp := one_pos.trans_le h1
  have hp' := hp.trans_le h2
  have hu := Real.log_le_sub_one_of_pos (div_pos hp' hp)
  rw [Real.log_div hp'.ne' hp.ne',le_sub_iff_add_le, le_div_iff₀ hp] at hu
  have hv := mul_le_mul_of_nonneg_right (show 4*t*B ≤ C+Real.log B from h) hp.le
  have hw := mul_le_mul_of_nonneg_left h2 (add_nonneg hC (Real.log_nonneg h1))
  apply le_of_mul_le_mul_right _ hp'
  linarith

def cover (C : ℝ) (k : ℕ) := vacuum k * Real.exp ((C + 1 + Real.log k)/4)

def clip (C t : ℝ) (k : ℕ) :=
  vacuum k * Real.exp (min (t*k) ((C + 1 + Real.log k)/4))

lemma cover_sum (C : ℝ) : Summable (fun i : ℕ => cover C (i+1)) := by
  have hs := (Real.summable_nat_rpow (p := -(5/4:ℝ))).2 (by norm_num)
  have hu := (summable_nat_add_iff 1).2 hs
  convert hu.mul_left (((4 * Real.pi)^(-(3/2:ℝ))) * Real.exp ((C+1)/4)) using 1
  funext i
  have hi : 0 < ((i+1:ℕ):ℝ) := by positivity
  unfold cover vacuum
  rw [Real.mul_rpow (by positivity) hi.le,add_div,Real.exp_add,div_eq_mul_one_div (Real.log _),
    ← Real.rpow_def_of_pos hi,show -(5/4:ℝ) = -(3/2:ℝ) + 1/4 by norm_num,
    Real.rpow_add hi]
  ring

lemma cover_le (C t : ℝ) (i : ℕ) : ‖clip C t (i+1)‖ ≤ cover C (i+1) := by
  have h := vacuum_pos (Nat.succ_pos i)
  rw [Real.norm_eq_abs,clip,abs_of_pos (by positivity),cover]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (min_le_right _ _)) h.le

lemma near_zero (hC : 0 ≤ C) : Tendsto (fun t => ∑' i : ℕ, clip C t (i+1))
    (𝓝 0) (𝓝 critical) := by
  apply tendsto_tsum_of_dominated_convergence (cover_sum C) _ (Eventually.of_forall (cover_le C))
  intro i
  have ht : Continuous (fun t => clip C t (i+1)) := by unfold clip; fun_prop
  have hi : 0 ≤ Real.log ((i+1:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_pos i)
  simpa only [clip,zero_mul,Real.exp_zero,mul_one,min_eq_left (show 0 ≤ (C+1+Real.log ((i+1:ℕ):ℝ))/4 by positivity)]
    using ht.tendsto 0

end Bulk.Clip
