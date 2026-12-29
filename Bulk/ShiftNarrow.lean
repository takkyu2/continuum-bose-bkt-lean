module

public import Bulk.ShiftPlan
public import Bulk.ShiftOrigin
public import Bulk.GapCut
public import Bulk.GapModel

/-! # Two-sided support up to a linear distance in the total winding -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Classical
open scoped ENNReal
open Bulk.Cut

open Bulk.Vector

def fraction (a G : ℝ) := share/108 * Real.exp (-(12*(2+G)^2/a))

lemma fraction_pos (a G : ℝ) : 0 < fraction a G := by
  unfold fraction
  have := share_pos
  positivity

set_option maxHeartbeats 900000 in
theorem narrow_points {C ω : ℝ} (Θ : ℝ) (hC : 0 < C) (hw : 0 < ω) :
    ∃ ρ₀ a : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ ∀ ρ ≥ ρ₀, ∀ v, Gap.Narrow v ρ C ω → ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ L₀ : ℝ, 1 ≤ L₀ ∧
        ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → ρ * L ^ 3 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 3 →
        ∀ r : ℝ, 0 ≤ r → r ≤ a*L/4 → ∀ w, inside r w →
          fraction a (width ρ T) * Real.exp (-(12/a*r^2/L)) / (Real.sqrt L)^3 ≤
            windProb v L T (n+1) w := by
  letI : ThermalWindow := ⟨Θ⟩
  letI : Regime := narrow hw
  obtain ⟨z,hz⟩ := coding
  obtain ⟨R,hR,hfac⟩ := exists_rate
  obtain ⟨M,p,q,k₀,hM,hp,hp1,hq,hmask⟩ := mix
  obtain ⟨F,ξ,hF,hξ,h⟩ := Gap.cut hM hp hp1 hq one_pos hC
  let a := speed R F
  have ha : 0 < a := by unfold a speed;positivity
  refine ⟨1+2/ξ,a,le_add_of_nonneg_right (by positivity),ha,fun ρ hρ₀ v hv T ht => ?_⟩
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hρ₀
  have hB : 1 / ρ < ξ := by
    have hρ2 : 2/ξ < ρ := by linarith
    rw [div_lt_iff₀ hξ] at hρ2
    rw [div_lt_iff₀ hρ]
    linarith
  have hT := ht.1
  obtain ⟨m₀,hm₀⟩ := hv.kernels
  obtain ⟨L₀,hL₀,hL⟩ := h (max (48*R) k₀)
  have hL := hL ρ T hρ hB (low_of_le hT ht.2)
  let G := width ρ T
  have hG : 0 < G := width_pos hρ hT
  refine ⟨max (max 1 L₀) ((4*(2+G)/a)^2),(le_max_left _ _).trans (le_max_left _ _),
    fun L n hl hn hn' r hr hr' w hw' => ?_⟩
  obtain ⟨h₀,hl'⟩ := max_le_iff.mp hl
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h₀
  have hposL := one_pos.trans_le h₁
  obtain ⟨u,hu,hu',hu''⟩ := nonzero_target hv.rep h₁ hT (Nat.succ_pos n) hr hw'
  refine le_trans ?_ hu''
  refine point_of_fare ha hposL (price_atom hv.rep hposL hT hρ (Nat.succ_pos n)
    (by simpa using hn') hz (by unfold fare;positivity) ?_)
  refine pass_price (by unfold fare;positivity) m₀ hv.rep.measurable hposL hT ?_
  intro m hm
  obtain ⟨p₀,hp₀⟩ := hL L m n h₂ (narrowGas hw (hm₀ m hm)) hv.range hn hn'
  refine ⟨p₀,fun P hP => ?_⟩
  obtain ⟨k,inst,s,t,j',J,r₀,ν,q₁,K₁,M₁,he,hk,hs,hsF,_,_,_,_,_,_,hj,W,hext,hrare⟩ := hp₀ P hP
  obtain ⟨hkr,hkk⟩ := max_le_iff.mp hk
  obtain ⟨d,hd,hd₁,hd₂,hd₃⟩ := trial_scale hR hF hs hsF hkr
  rw [he] at hl' hposL hr' hu' ⊢
  rw [Nat.mul_one] at hext
  refine priced_grid hv.rep hs hT hj (hmask k hkk) (hfac _ _ (by omega) hd₁) hext hrare hz hu ?_
  exact schedule ha hG hposL hl' hr' hu' hd hd₂ hd₃

end Bulk.RelayShift
