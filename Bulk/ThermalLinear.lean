module

public import Bulk.ThermalUniform

/-! # One tagged particle supplies a factor of the density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Normal

open MeasureTheory Filter Topology
open BoseGas2D.Gas BoseGas2D.Gas.Disk
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {r t d L : ℝ}

def positiveRatio (v : Space → ℝ≥0∞) (t C c : ℝ) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∀ m j N : ℕ, (N : ℝ) ≤ t * L^3 →
    ∀ k, 1 ≤ k → k ≤ N → torusPart v L 1 m j (N-k) ≤
      ENNReal.ofReal (C * t * Real.exp (-c*k)) * torusPart v L 1 m j N

theorem linear (hr : 0 < r) (h : r < critical) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ v : Space → ℝ≥0∞, IsRepulsive v → ∀ t, 0 < t → t ≤ r →
        t * strength v ^ 3 ≤ δ → positiveRatio v t C c := by
  obtain ⟨d,C,hd,hC,hb⟩ := uniform hr h
  have hf := factor_pos r d
  refine ⟨threshold r d,C * Real.exp d * factor r d,d,threshold_pos r hd,by positivity,
    hd,fun v hv t ht htr htv L hL m j N hN k hk1 hk => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hk1
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ N)
  have hN' : (l:ℝ) ≤ t * L^3 := (Nat.cast_le.mpr (Nat.le_succ l)).trans hN
  have hnn : ((l+1:ℕ):ℝ) ≤ t * 1 * L^3 := by rwa [mul_one]
  have hm := ratio_many hv one_pos (one_pos.trans_le hL) one_pos ht m j (l+1) hnn 1 (by omega)
  rw [Nat.add_sub_cancel,pow_one] at hm
  rw [Nat.add_sub_add_right]
  refine (hb v hv t ht htr htv L hL m j l hN' i (by omega)).trans ?_
  refine (mul_le_mul_right hm _).trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (cost_bound hr hd ht htr htv)
    (by positivity : 0 ≤ C * Real.exp (-d * (i:ℝ)))).trans_eq ?_
  rw [Nat.cast_add_one,show -d * (i:ℝ) = d + -d*(i+1:ℝ) by ring,Real.exp_add]
  ring

end Bulk.Normal
