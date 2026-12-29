module

public import Bulk.WindJoint
public import Bulk.BatchPhysical
public import Bulk.WindLow

/-! # Volume and density uniform winding estimates for a fixed interaction -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Winding

open MeasureTheory Bulk.Vector Cut
open BoseGas2D.Gas (orbit)
open scoped ENNReal

variable {ρ T L : ℝ}

open Bulk.Cube

theorem fixed_low {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A : ℝ} (hA : 0 < A) :
    ∃ ρ₀ c C h d r : ℝ, 0 < ρ₀ ∧ 0 < c ∧ 0 < C ∧ 0 < h ∧ 0 < d ∧ 0 < r ∧
      ∀ ρ T, 0 < ρ → ρ ≤ ρ₀ → 0 < T → T ≤ A*ρ →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
        ρ * L^3 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2 * ρ * L^3 →
        let B := ρ*L/T
        (∀ m : Fin 3 → ℤ,
          let q := (m 0 : ℝ)^2 + (m 1 : ℝ)^2 + (m 2 : ℝ)^2
          windProb v L T (n+1) m ≤ C / (Real.sqrt B)^3 * Real.exp (-(q/(8*B))) ∧
          (q ≤ h*B → c / (Real.sqrt B)^3 ≤ windProb v L T (n+1) m)) ∧
        d/2 ≤ boseMean v L T (n+1) (fun π u =>
          if d*(n+1) ≤ ((orbit π 0).card:ℝ) ∧
            ∃ i : Fin 3, r * Real.sqrt B < |((∑ j, u j i : ℤ):ℝ)| then 1 else 0) := by
  obtain ⟨ρ₀,a,_,d,hρ₀,ha,_,hd,ho⟩ := Gap.fixed_uniform hv hi hA
  let C := peakBound a / area
  let r := min 1 (d / (54*C))
  have hΩ := area_pos
  have hC : 0 < C := div_pos (peakBound_pos ha) area_pos
  have hr : 0 < r := by unfold r;positivity
  have hr' : r ≤ 1 := min_le_left _ _
  refine ⟨ρ₀, Real.exp (-6)/(2*area),C,width a,d,r,hρ₀,by positivity,hC,width_pos ha,
    hd,hr,fun ρ T hρ' hρ hT ht => ?_⟩
  obtain ⟨L₁,hL₁,hl⟩ := ho ρ T hρ' hρ hT ht
  refine ⟨max L₁ (T*(1/r)^2 / ρ),lt_max_of_lt_left hL₁,fun n L hL hn₁ hn₂ => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hL
  have hL' : 0 < L := by linarith
  obtain ⟨hb,hs⟩ := wide hρ' hT hr hr' h₂
  obtain ⟨h,hu⟩ := hl L n h₁ hn₁ hn₂
  have hp := points hv hρ' hL' hT ha (n:=n) (by simpa using hn₂) hb hu
  have hb' := one_pos.trans_le hb
  have hc (m : Fin 3 → ℤ) : windProb v L T (n+1) m ≤ C/(Real.sqrt (ρ*L/T))^3 := by
    refine (hp m).1.trans (mul_le_of_le_one_right (by positivity : 0 ≤ C/(Real.sqrt (ρ*L/T))^3)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)))
    unfold radiusSq
    positivity
  have hj := join hv hL' hT n hb' hd hC hr hr' (min_le_right _ _) hs h.2.2.2.2.2.2.1 hc
  refine ⟨hp,?_⟩
  convert hj using 1
  unfold prob tail tagged
  congr 1
  funext π u
  split_ifs <;> rfl

end Bulk.Winding
