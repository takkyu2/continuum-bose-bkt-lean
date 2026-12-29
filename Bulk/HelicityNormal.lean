module

public import Bulk.HelicityOrder

/-! # Vanishing of both envelopes above any fixed ideal-temperature excess -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.NearIdeal
open MeasureTheory
open scoped ENNReal Nat
open Filter Topology
variable {v : Space → ℝ≥0∞} {L T ρ ε Δ d D a c : ℝ} {n N : ℕ}

variable {C b B : ℝ} {U : ℕ → ℝ}



lemma upper_point (hv : IsRepulsive v) (hT : 0 < T) (p : ℝ × ℕ) (hL : 0 < p.1)
    (h : normalBounds v p.1 T p.2 C c B b U) :
    sSup (helicityValues v T p) ≤
     2*density p*(C*(density p/(√T)^3))*Real.exp (-c*(√T*p.1)) := by
  refine csSup_le (occupied v T p) ?_
  rintro _ ⟨z,hz,rfl⟩
  rw [convention hv hL hT]
  have hu := (h.2.1 z).2
  change stiffness v p.1 T (p.2+1) z ≤
    C*(density p/(√T)^3)*Real.exp (-c*(√T*p.1))*‖z‖^2 at hu
  rw [hz,mul_one] at hu
  rw [mul_assoc (2*density p)]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

lemma decay (ρ : ℝ) (hT : 0 < T) (hc : 0 < c) (C : ℝ) :
    Tendsto (fun p => 2*density p*(C*(density p/(√T)^3))*Real.exp (-c*(√T*p.1)))
      (thermodynamic ρ) (𝓝 0) := by
  have hh := ((length_limit ρ).const_mul_atTop (Real.sqrt_pos.mpr hT)).const_mul_atTop hc
  have h := density_limit ρ
  have ht := ((h.const_mul 2).mul ((h.div_const ((√T)^3)).const_mul C)).mul
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hh)
  simpa only [Function.comp_def,neg_mul,mul_zero] using ht

lemma zero (hv : IsRepulsive v) (hρ : 0 < ρ) (hT : 0 < T) (hc : 0 < c)
    (h : ∀ᶠ p in thermodynamic ρ, normalBounds v p.1 T p.2 C c B b U) :
    lowerHelicity v ρ T = 0 ∧ upperHelicity v ρ T = 0 := by
  have := boxes_exist hρ
  have hu : Tendsto (fun p => sSup (helicityValues v T p)) (thermodynamic ρ) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (decay ρ hT hc C)
      ((bounded hv hT ρ).mono fun _ hp => hp.1.trans hp.2.1) ?_
    filter_upwards [h,large ρ] with p hp hl
    exact upper_point hv hT p hl hp
  obtain ⟨h₁,h₂,_⟩ := envelopes hv hρ hT
  exact ⟨le_antisymm (h₂.trans_eq hu.limsup_eq) h₁,hu.limsup_eq⟩

theorem normal (hv : IsRepulsive v) (hi : 0 < strength v) (he : 0 < ε) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ T, 0 < ρ → ρ ≤ ρ₀ →
      (1+ε)*idealTemperature ρ ≤ T →
      lowerHelicity v ρ T = 0 ∧ upperHelicity v ρ T = 0 := by
  obtain ⟨δ,C,c,B,b,U,hδ,_,hc,_,_,_,h⟩ := Normal.above_ideal he
  refine ⟨δ/(strength v)^3,by positivity,?_⟩
  intro ρ T hρ hd ht
  have hT := (mul_pos (by positivity : 0 < 1+ε) (ideal_pos hρ)).trans_le ht
  refine zero (B:=B) (b:=b) (U:=U) (C:=C) hv hρ hT hc ?_
  have hl := (length_limit ρ).const_mul_atTop (Real.sqrt_pos.mpr hT)
  filter_upwards [large ρ,hl.eventually (eventually_ge_atTop 1),
    (density_limit ρ).eventually (ge_mem_nhds
      (show ρ < (1+ε)*ρ by nlinarith))] with p hp h₁ h₂
  exact h v hv ρ T hρ ((le_div_iff₀ (by positivity)).mp hd) ht p.2 p.1 h₁
    ((div_le_iff₀ (by positivity : 0 < p.1^3)).mp h₂)

end Bulk.NearIdeal
