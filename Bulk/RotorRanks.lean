module

public import Bulk.RotorEvent

/-! # Several large cycles given any event meeting the linear winding window -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open Classical
open scoped ENNReal

theorem fixed_accessible (r : ℕ) [NeZero r] {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A : ℝ} (hA : 0 < A) :
    ∃ d₀ u y a : ℝ, 0 < d₀ ∧ 0 < u ∧ 0 < y ∧ 0 < a ∧
    ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      let B := d*L/T
      ∀ E : Set (Fin 3 → ℤ), (∃ w ∈ E, ∀ i, |(w i:ℝ)| ≤ a*B) →
        0 < sectorMean v L T (n+1) E (fun _ => 1) ∧
        sectorCycles v L T n E u ∧ sectorRanks r v L T n E y := by
  obtain ⟨d₁,u,D,hd₁,hu,hD,h₁⟩ := Pinned.fixed_rare hv hi hA
  obtain ⟨d₂,y,F,hd₂,hy,hF,h₂⟩ := Many.fixed_rare r hv hi hA
  obtain ⟨d₃,a,c,C,hd₃,ha,hc,hC,h₃⟩ := fixed_gaussian hv hi hA
  refine ⟨min d₁ (min d₂ d₃),u,y,a,by positivity,hu,hy,ha,fun d T hd hd' hT ht => ?_⟩
  rw [le_min_iff,le_min_iff] at hd'
  obtain ⟨L₁,hL₁,h₁⟩ := h₁ d T hd hd'.1 hT ht
  obtain ⟨L₂,_,h₂⟩ := h₂ d T hd hd'.2.1 hT ht
  obtain ⟨L₃,_,h₃⟩ := h₃ d T hd hd'.2.2 hT ht
  have hb : 0 < Real.sqrt (strength v*d) := by positivity
  obtain ⟨L₄,h₄⟩ := exponential_threshold (a:=a) hD hd hT hb hc hC
  obtain ⟨L₅,h₅⟩ := exponential_threshold (a:=a) hF hd hT hb hc hC
  refine ⟨max L₁ (max L₂ (max L₃ (max L₄ L₅))),hL₁.trans (le_max_left _ _),
    fun L n hL hl hn E hE => ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨hl₁,hl₂,hl₃,hl₄,hl₅⟩ := hL
  obtain ⟨w,hw,hw'⟩ := hE
  have hL1 := hL₁.trans hl₁
  have hL0 := one_pos.trans_le hL1
  have hw₀ := h₃ L n hl₃ hl hn (a*(d*L/T)) (by positivity) le_rfl w hw'
  have hP := hw₀.trans (one_le_event hv hL0 hT _ hw)
  have hD' := (h₄ L hL1 hl₄).trans hP
  have hF' := (h₅ L hL1 hl₅).trans hP
  exact ⟨lt_of_lt_of_le (by positivity) hD',h₁ L n hl₁ hl hn E hD',h₂ L n hl₂ hl hn E hF'⟩

end Bulk.Roll
