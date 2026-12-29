module

public import Bulk.Ideal
public import Bulk.ThermalMass
public import Bulk.CapeBound

/-! # The exact ideal-temperature deficit and the particle-number window -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.NearIdeal
open MeasureTheory Finset
open scoped ENNReal Nat
open Filter Topology
variable {v : Space → ℝ≥0∞} {L T ρ ε Δ d D a c : ℝ} {n N : ℕ}



def deficit (ε : ℝ) := 1 - (1-ε)^(3/2:ℝ)

lemma deficit_range (hε : 0 < ε) (hε' : ε < 1) :
    0 < deficit ε ∧ deficit ε < 1 := by
  have h₀ := sub_pos.mpr hε'
  have h₁ : 1-ε < 1 := by linarith
  have h₂ : (1-ε)^(3/2:ℝ) < 1 := by
    simpa using Real.rpow_lt_rpow h₀.le h₁ (show (0:ℝ) < 3/2 by norm_num)
  exact ⟨sub_pos.mpr h₂,sub_lt_self _ (Real.rpow_pos_of_pos h₀ _)⟩

lemma capacity (hε : ε < 1) (hρ : 0 < ρ) (hT : 0 < T)
    (ht : T ≤ (1-ε)*idealTemperature ρ) :
    critical*(√T)^3 ≤ (1-deficit ε)*ρ := by
  have h := sub_pos.mpr hε
  have hi := ideal_pos hρ
  have hc := critical_pos
  rw [← Normal.thermal_eq hT,deficit,sub_sub_cancel]
  calc
    _ ≤ critical*thermal ((1-ε)*idealTemperature ρ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le ht (by norm_num : (0:ℝ) ≤ 3/2)) hc.le
    _ = _ := by
      rw [show thermal ((1-ε)*idealTemperature ρ) =
        (1-ε)^(3/2:ℝ)*thermal (idealTemperature ρ) from Real.mul_rpow h.le hi.le,ideal_scale hρ]
      field_simp

lemma window (hΔ' : Δ < 1) (hρ : 0 < ρ) (hL : 0 < L)
    (h : |(N:ℝ)/(ρ*L^3)-1| ≤ Δ/8) :
    (1-Δ/8)*ρ*L^3 ≤ N ∧ (N:ℝ) ≤ (1+Δ/8)*ρ*L^3 ∧
    ρ*L^3/2 ≤ N ∧ (N:ℝ) ≤ 2*ρ*L^3 := by
  have hv : 0 < ρ*L^3 := by positivity
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hl := (le_div_iff₀ hv).mp (show 1-Δ/8 ≤ (N:ℝ)/(ρ*L^3) by linarith)
  have hu := (div_le_iff₀ hv).mp (show (N:ℝ)/(ρ*L^3) ≤ 1+Δ/8 by linarith)
  have hz := mul_lt_of_lt_one_left hv hΔ'
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma inside (hΔ : 0 < Δ) (hΔ' : Δ < 1) (hρ : 0 < ρ) (hL : 0 < L)
    (hc : critical*(√T)^3 ≤ (1-Δ)*ρ)
    (h : |(N:ℝ)/(ρ*L^3)-1| ≤ Δ/8) :
    Cape.Band ((1+Δ/4)*ρ) T (Δ/256) L N := by
  obtain ⟨hl,hu,_⟩ := window hΔ' hρ hL h
  have hz := mul_lt_of_lt_one_left (show 0 < Δ*ρ*L^3 by positivity) hΔ'
  have hw := mul_lt_of_lt_one_left (show 0 < ρ*L^3 by positivity) hΔ'
  have hc' := mul_le_mul_of_nonneg_right hc (show 0 ≤ L^3 by positivity)
  have hv : 0 < Δ*ρ*L^3 := by positivity
  exact ⟨⟨⟨by linarith,by linarith,by linarith⟩,by linarith⟩,by linarith⟩

end Bulk.NearIdeal
