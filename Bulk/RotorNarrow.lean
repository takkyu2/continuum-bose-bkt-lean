module

public import Bulk.RotorSupply
public import Bulk.RotorBand
public import Bulk.RotorScale
public import Bulk.GapModel

/-! # Uniform Gaussian lower bounds after both grid limits -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift
open scoped ENNReal

set_option maxHeartbeats 1050000 in
theorem narrow_point {C ω V Θ : ℝ} (hΘ : 0 < Θ) (hC : 0 < C) (hw : 0 < ω) (hV : 0 < V) :
    ∃ ρ₀ a : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ ∀ ρ ≥ ρ₀, ∀ v, Gap.Narrow v ρ C ω →
      (∀ x, v x ≤ ENNReal.ofReal (V*ρ^2)) → ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ L₀ : ℝ, 0 < L₀ ∧
        ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → ρ * L ^ 3 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 3 →
        ∀ r : ℝ, r ≤ a*(ρ*L/T)/4 → ∀ w, inside r w →
          fraction a (width 1 1) * Real.exp (-(12/a*r^2/(ρ*L/T))) / (Real.sqrt (ρ*L/T))^3 ≤
            windProb v L T (n+1) w := by
  let _ : ThermalWindow := ⟨Θ⟩
  let _ : Regime := narrow hw
  obtain ⟨R,hR,hfac⟩ := rate_for_all
  obtain ⟨M,p,q,hM,hp,hp1,hq,hmask⟩ := mix
  obtain ⟨D,η,A,c,hD,hη,hA,hc,h⟩ := Gap.rotor_cut hM hp hp1 hq one_pos hC hV
  have ht : Filter.Tendsto (fun ρ : ℝ => A * Real.exp (-(c*ρ))) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop hc)).const_mul A
  obtain ⟨d,hd⟩ := Filter.eventually_atTop.mp (ht.eventually_le_const (show 0 < q/4 by positivity))
  let ξ := min η (1/(1+Θ))
  have hξ : 0 < ξ := by unfold ξ;positivity
  let a := speed R D * ξ / 4
  have ha : 0 < a := by unfold a speed;positivity
  refine ⟨max (1+4/ξ) d,a,(le_add_of_nonneg_right (by positivity)).trans (le_max_left _ _),
    ha,fun ρ hρ₀ v hv height T ht => ?_⟩
  obtain ⟨hρ1,hρ2⟩ := max_le_iff.mp hρ₀
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hρ1
  have hT := ht.1
  obtain ⟨b,t,hb,ht',hbξ,hcount⟩ := allocation hξ (min_le_right _ _) hρ1 hT ht.2
  obtain ⟨δ,hδ,hδ1,hδt⟩ := loss_choice hb ht'
  obtain ⟨k₁,h₁⟩ := hmask δ hδ hδ1
  obtain ⟨k₂,h₂⟩ := hfac δ hδ
  obtain ⟨m₀,hm₀⟩ := hv.kernels
  obtain ⟨L₀,hL₀,hL⟩ := h (max k₁ k₂)
  have hL := hL b hb ρ T hρ (hbξ.trans_le (min_le_left _ _)) (low_of_le hT ht.2)
    (hd ρ hρ2)
  let B := (4*(2+width 1 1)/a)^2
  refine ⟨max L₀ (B*T/ρ),lt_max_of_lt_left hL₀,fun L n hl hn hn' r hr w hw' => ?_⟩
  obtain ⟨hl₁,hl₂⟩ := max_le_iff.mp hl
  have hposL := hL₀.trans_le hl₁
  have hB : B ≤ ρ*L/T := (le_div_iff₀ hT).mpr ((div_le_iff₀' hρ).mp hl₂)
  refine redeem (m₀:=m₀) hv.rep hposL hT hρ hn' ha hB ?_ hr hw'
  intro m hm
  obtain ⟨p₀,hp₀⟩ := hL L m n hl₁ (narrowGas hw (hm₀ m hm)) hv.range height hn hn'
  exact ⟨p₀,fun P hP => supply hv.rep hposL hT hD hR hp hb ht' hδ hδ1 hδt h₁ h₂ hcount (hp₀ P hP)⟩

end Bulk.Roll
