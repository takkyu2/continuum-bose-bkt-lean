module

public import Bulk.SpreadForm
public import Bulk.LowDefs

/-! # Finite-range interactions seen in units of the healing length -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

/-- This is a condition on the pair potential alone. The small test may vanish
on a whole neighbourhood of the origin. Its height is allowed to diverge. -/
structure KernelTest (v : Space → ℝ≥0∞) (ρ ω : ℝ) (m : ℕ) : Prop where
  cut : 1 ≤ m
  rep : IsRepulsive v
  outside : ∀ z, 1 < ‖z‖ → v z = 0
  total : strength v ≤ 16/ρ
  window : ∃ (φ : Space → ℝ) (A r : ℝ), 0 ≤ A ∧ A ≤ m ∧ 0 < r ∧ A*r^2 ≤ 1 ∧
    r^3*ρ^2 ≤ 1 ∧ Spread.Seed φ A r (ω/ρ) ∧ ∀ x, ENNReal.ofReal (φ x) ≤ v x

def scaleCost (ω u : ℝ) := min 1 (ω / (8192 * Spread.vol 1 * u * 1458))

lemma cost_pos (hw : 0 < ω) (hu : 0 < u) : 0 < scaleCost ω u := by
  have hb := Spread.vol_pos one_pos
  unfold scaleCost;positivity

def small (H : ℝ) := min (H/1458) (1458/H)

lemma small_pos (hH : 0 < H) : 0 < small H := by unfold small;positivity

lemma spacing {r : ℝ} (hr : 0 < r) (hR : r^3*ρ^2 ≤ 1) (hρ : 0 < ρ)
    (hH : 0 < H) (hb : 1/ρ < small H) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ r ≤ t ∧ H*ρ*t^3 = 1458 := by
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hb
  rw [div_lt_div_iff₀ hρ (by norm_num)] at h1
  rw [div_lt_div_iff₀ hρ hH] at h2
  let t : ℝ := (1458/(H*ρ)) ^ ((3:ℝ)⁻¹)
  have ht : t^3 = 1458/(H*ρ) := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hh : t^3 ≤ 1 := ht.trans_le ((div_le_one (by positivity)).mpr (by linarith))
  have ht0 : 0 < t := by unfold t; positivity
  refine ⟨t,ht0,le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) zero_le_one (by simpa using hh),?_,by rw [ht]; field_simp⟩
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) ht0.le
  rw [ht,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ hρ).mp
  calc
    _ = (r^3*ρ^2)*H := by ring
    _ ≤ 1*H := by gcongr
    _ ≤ 1458*ρ := h2.le

end Bulk.Dense
