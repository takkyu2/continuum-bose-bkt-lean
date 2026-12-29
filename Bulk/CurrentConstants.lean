module

public import Bulk.CurrentFit
public import Bulk.CurrentGrowth
public import Bulk.CurrentReal

/-! # A single choice of constants for all wells at or below the chosen activity -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Current
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}
open Lagoon
variable {π : Perm (Fin n)} {u w M H : ℝ≥0∞} {g : Fin n → ℝ≥0∞}

theorem select_plan (hv : IsRepulsive v) (hi : 0 < strength v) (hc : 0 < c) :
    ∃ b A R : ℝ, 1 ≤ b ∧ 0 < A ∧ 0 < R ∧ ∀ d T : ℝ, 0 < d → b*d ≤ 1 → b*d ≤ T →
      critical*(√T)^3 ≤ d →
      ∀ᶠ L : ℝ in atTop, ∃ hL : 0 < L, ∃ hT : 0 < T, ∀ s : ℝ, A ≤ s*√d →
        ∃ (ε : ℝ) (k : ℕ) (u H : ℝ≥0∞), Plan hv hL (one_div_pos.mpr hT) s ε k u H
          (ENNReal.ofReal (Real.exp (c*(d*(1/T))))) (ENNReal.ofReal b)
          (ENNReal.ofReal (R*d*s^3)) := by
  obtain ⟨a,C,ha,ha',hC,hr⟩ := localized hv hi
  let b := max 1 (max (32/critical) (16*Real.exp (3*c)/a))
  let ε := 1/(16*Real.exp (3*c))
  let R := max (1/critical) (max (128*(b+1)) (32*C*b))
  have hcrit := critical_pos
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := by
    unfold ε
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.one_le_exp (show 0 ≤ 3*c by positivity)]
  have hb : 1 ≤ b := le_max_left _ _
  have hb' := zero_lt_one.trans_le hb
  have ha₀ : 16*Real.exp (3*c) ≤ a*b := by
    rw [mul_comm a b,← div_le_iff₀ ha]
    exact le_max_of_le_right (le_max_right _ _)
  have hb₀ : 32 ≤ b*critical := (div_le_iff₀ hcrit).mp
    (le_max_of_le_right (le_max_left _ _))
  have hr₁ : 1/critical ≤ R := le_max_left _ _
  have hr₂ : 128*(b+1) ≤ R := le_max_of_le_right (le_max_left _ _)
  have hr₃ : 32*C*b ≤ R := le_max_of_le_right (le_max_right _ _)
  refine ⟨b,32/ε,R,hb,by positivity,lt_of_lt_of_le (by positivity) hr₁,?_⟩
  intro d T hd hd' hdt hu
  have hdT := (le_mul_of_one_le_left hd.le hb).trans hdt
  have hT := hd.trans_le hdT
  have ht := one_div_pos.mpr hT
  have huh : 32 ≤ b*d*(1/T)*√(1/T) := by
    rw [cold_bound hT]
    exact (mul_le_mul_of_nonneg_right hb₀ (by positivity : 0 ≤ (√T)^3)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu hb'.le)
  obtain ⟨k,hk,hk₁,hk₂⟩ := steps hd hT hdT
  have ht' : d*(1/T) ≤ 1 := by rw [← mul_div_assoc,mul_one]; exact (div_le_one hT).mpr hdT
  have ht'' : b*d*(1/T) ≤ 1 := by rw [← mul_div_assoc,mul_one]; exact (div_le_one hT).mpr hdt
  obtain ⟨h₁,h₅,h₆⟩ := growth ha ha' hb' hc ht' hk₁ hk₂ ha₀
  rw [← mul_assoc b] at h₁ h₅
  filter_upwards [turns_bound hT hd hu k,eventually_ge_atTop (√(1/T))] with L hw hL
  have hL' := (Real.sqrt_pos.mpr ht).trans_le hL
  refine ⟨hL',hT,fun s hs => ?_⟩
  obtain ⟨hs',hwidth⟩ := scale hd hT he he' hk hk₂ hs
  have hp := (Real.sqrt_pos.mpr ht).trans_le hs'
  have h₃ : 4*(C*(b*d)*(2*s)^3) ≤ R*d*s^3 := by
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr₃ hd.le)
      (pow_nonneg hp.le 3) using 1
    ring
  exact ⟨ε,k,_,_,plan_real
    (rule_of_local hv hL' ht hr ha (mul_pos hb' hd) hd' hL hs' huh ht'')
    hp hk (by positivity) (by positivity) (Real.one_le_exp (by positivity))
    h₁ (occupation_fit hd hT hu hs' hwidth he' hr₁) h₃ (volume_bound hp hd hb' hr₂ hw)
    h₅ hwidth h₆⟩

end Bulk.Current
