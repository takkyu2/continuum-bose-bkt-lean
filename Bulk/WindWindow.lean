module

public import Bulk.WindCentral

/-! # Counting lattice points in a cube on the winding scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Winding

open MeasureTheory Bulk.Vector Cut
open BoseGas2D.Gas (orbit)
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {ρ L T B : ℝ} {n : ℕ}

def window (r : ℝ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-⌊r⌋) ⌊r⌋)

lemma card_window {r : ℝ} (hr : 1 ≤ r) : ((window r).card:ℝ) ≤ (3*r)^3 := by
  have hp : 0 ≤ ⌊r⌋ := Int.floor_nonneg.mpr (by linarith)
  rw [window,Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rw [← Int.cast_natCast (R:=ℝ), Int.toNat_of_nonneg (by omega)]
  push_cast
  have h : (0:ℝ) ≤ ⌊r⌋ := by exact_mod_cast hp
  exact pow_le_pow_left₀ (by linarith) (by linarith [Int.floor_le r]) 3

lemma in_window {r : ℝ} {w : Fin 3 → ℤ} (h : ∀ i, |(w i:ℝ)| ≤ r) :
    w ∈ window r := by
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  obtain ⟨ha,hb⟩ := abs_le.mp (h i)
  refine ⟨?_,Int.le_floor.mpr hb⟩
  rw [neg_le]
  apply Int.le_floor.mpr
  rw [Int.cast_neg]
  linarith

lemma card_cost {c C r : ℝ} (_hc : 0 < c) (hC : 0 < C)
    (hr : 0 < r) (h₁ : r ≤ 1) (h₂ : r ≤ c / (54*C))
    (hB : 0 < B) (hs : 1 ≤ r * Real.sqrt B) :
    ((window (r*Real.sqrt B)).card:ℝ) * (C / (Real.sqrt B)^3) ≤ c/2 := by
  have h : r^3 ≤ r := by nlinarith [mul_nonneg hr.le (show 0 ≤ 1 - r^2 by nlinarith)]
  refine (mul_le_mul_of_nonneg_right (card_window hs) (by positivity : 0 ≤ C / (Real.sqrt B)^3)).trans ?_
  rw [show (3*(r*Real.sqrt B))^3 * (C/(Real.sqrt B)^3) = 27*r^3*C by field_simp; ring]
  have := (le_div_iff₀ (by positivity : 0 < 54*C)).mp h₂
  nlinarith [mul_le_mul_of_nonneg_right h hC.le]

end Bulk.Winding
