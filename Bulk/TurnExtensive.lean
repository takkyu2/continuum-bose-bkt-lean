module

public import Bulk.LocalRequirement
public import Bulk.TurnScale
public import Bulk.TurnLimit

/-! # Uniform extensive lower bound on the largest cycle of the continuum gas -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}
open Cut Limit


variable [Profile]

theorem extensive (Θ : ℝ) (hnr : Local.near Profile.shape Θ) :
    ∃ ρ₀ c : ℝ, 1 ≤ ρ₀ ∧ 0 < c ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
        ρ * L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*ρ*L^3 →
          c*(n+1) ≤ boseMean (softCore ρ) L T (n+1) (fun π _ => longest π) := by
  letI : ThermalWindow := ⟨Θ⟩
  letI : Local.Access := ⟨hnr⟩
  obtain ⟨b,u,hc⟩ := calibrated
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 24) hc.bpos
  have hb0 := zero_lt_one.trans_le hb
  let p := 1/(16*(b:ℝ)^6)
  have hp : 0 < p := by unfold p;positivity
  have hp' : p ≤ 1 := by
    unfold p;rw [div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ hb (n := 6)]
  have hs : (b:ℝ)^6 * (2*p) ≤ 1/8 := by
    unfold p; apply le_of_eq;field_simp;ring
  obtain ⟨D,ξ,A,a,hD,hξ,hA,ha,h⟩ := prepare hp hp' hs
  have ht : Filter.Tendsto (fun ρ : ℝ => A * Real.exp (-(a*ρ))) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop ha)).const_mul A
  obtain ⟨d,hd⟩ := Filter.eventually_atTop.mp (ht.eventually_le_const (show 0 < p/4 by positivity))
  let c := ξ/128/((b:ℝ)*D)^3
  have hc0 : 0 < c := by unfold c;positivity
  refine ⟨max 1 (max d (2*u/ξ)),c,le_max_left _ _,hc0, fun ρ hρ₀ T hT => ?_⟩
  obtain ⟨hρ1,hρd,hρu⟩ : 1 ≤ ρ ∧ d ≤ ρ ∧ 2*u/ξ ≤ ρ := by simpa only [max_le_iff] using hρ₀
  have hρ : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨m,hm,hmξ,hξm⟩ := multiplicity hc hξ hρ hρu
  obtain ⟨L₀,hL₀,hw⟩ := h m hm ρ T hρ hmξ (low_of_le hT.1 hT.2) (hd ρ hρd)
  refine ⟨L₀,hL₀, fun n L hL h₁ h₂ => ?_⟩
  have hL0 := hL₀.trans_le hL
  have hbase : 0 ≤ base b m D L := by unfold base;positivity
  refine le_trans ?_ (lower (Soft.repulsive hρ) hL0 hT.1 hbase (n := n+1) long_nn
    (fun l hl => hw L l n hL hl h₁ h₂))
  calc c*(n+1) ≤ c*(2*ρ*L^3) := mul_le_mul_of_nonneg_left h₂ hc0.le
    _ = 2*(ξ/128*ρ)*(L/((b:ℝ)*D))^3 := by unfold c;ring
    _ ≤ base b m D L := by unfold base;gcongr

end Bulk.Turn
