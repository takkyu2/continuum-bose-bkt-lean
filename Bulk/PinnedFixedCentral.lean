module

public import Bulk.PinnedFixed
public import Bulk.PinnedPhysicalWind
public import Bulk.PinnedCentral

/-! # Every central winding sector supports macroscopic cycles, uniformly in dilution -/

@[expose] public section
noncomputable section

open MeasureTheory Set Classical
open scoped ENNReal

namespace Bulk.Pinned

theorem fixed_central {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A : ℝ} (hA : 0 < A) :
    ∃ d₀ u c h : ℝ, 0 < d₀ ∧ 0 < u ∧ 0 < c ∧ 0 < h ∧
    ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      let B := d*L/T
      ∀ w : Fin 3 → ℤ, (w 0 : ℝ)^2 + (w 1 : ℝ)^2 + (w 2 : ℝ)^2 ≤ h*B →
        c / (Real.sqrt B)^3 ≤ windProb v L T (n+1) w ∧ sectorCycles v L T n {w} u := by
  obtain ⟨d₁,u,C,hd₁,hu,hC,hE⟩ := fixed_events hv hi hA
  obtain ⟨d₂,c,_,h,_,_,hd₂,hc,_,hh,_,_,hW⟩ := Winding.fixed_low hv hi hA
  refine ⟨min d₁ d₂,u,c,h,by positivity,hu,hc,hh,fun d T hd hd' hT ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hd'
  obtain ⟨L₁,hL₁,hA⟩ := hE d T hd h₁ hT ht
  obtain ⟨L₂,_,hB⟩ := hW d T hd h₂ hT ht
  let C' := C/(√d)^3
  have hC' : 0 < C' := by unfold C';positivity
  refine ⟨max L₁ (max L₂ ((C'/c)^2 * (d/T)^3)),hL₁.trans (le_max_left _ _),
    fun L n hL hl hu w hw => ?_⟩
  rw [max_le_iff,max_le_iff] at hL
  obtain ⟨hl₁,hl₂,hl₃⟩ := hL
  have h3 := (hB n L hl₂ hl hu).1 w |>.2 hw
  refine ⟨h3,hA L n hl₁ hl hu {w} ?_⟩
  rw [one_sector,mul_pow,div_mul_eq_div_div]
  exact (volume_beats hd (hL₁.trans hl₁) hT hC' hc hl₃).trans h3

end Bulk.Pinned
