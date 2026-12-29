module

public import Bulk.ManySectors
public import Bulk.PackingPhysical

/-! # Ranked cycles — Cycles conditioned on events rarer than the exponential of minus the side length -/

@[expose] public section
noncomputable section
namespace Bulk.Many

open MeasureTheory Set Classical
open scoped ENNReal

open Gap Pinned

theorem fixed_rare (r : ℕ) [NeZero r] {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A : ℝ} (_hA : 0 < A) :
    ∃ d₀ u C : ℝ, 0 < d₀ ∧ 0 < u ∧ 0 < C ∧
    ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      ∀ E : Set (Fin 3 → ℤ),
        2 * Real.exp (-(C * (Real.sqrt (strength v*d)*L)^(23/22:ℝ))) ≤
          sectorMean v L T (n+1) E (fun _ => 1) →
        sectorRanks r v L T n E u := by
  obtain ⟨ω,R,hv'⟩ := Dense.portion hv hi
  let I := strength v
  have hI : 0 < I := hi
  have hr : 0 < R/I := div_pos hv'.radius hI
  obtain ⟨M,hM,hm⟩ := hv.bounded
  obtain ⟨D,u,C,hD,hu,hC,hcyc⟩ := ranked_sectors r (A/I) (by positivity : 0 < M*I^2) hr hv'.fraction
  obtain ⟨d₀,hd₀,hs⟩ := narrow_physical hv' D (one_pos.trans_le hD)
  refine ⟨d₀,u,(C^Surge.stretch * 16384)⁻¹,hd₀,hu,by positivity,fun d T hd hd₀' hT hT' => ?_⟩
  let b := √(I*d)
  have hb : 0 < b := by unfold b; positivity
  have he : b^2 = I*d := Real.sq_sqrt (by positivity)
  let ρ := d/b^3
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨hρ₀,_,hnar⟩ := hs d hd hd₀'
  have ht : 0 < T/b^2 ∧ T/b^2 ≤ A/I := by
    refine ⟨by positivity,?_⟩
    rw [he,div_le_div_iff₀ (by positivity) hI]
    linarith only [mul_le_mul_of_nonneg_left hT' hI.le]
  obtain ⟨L₂,hL₂,h₂⟩ := hcyc ρ hρ₀ _ hnar (height hm hb he) _ ht
  refine ⟨max 1 (L₂/b),le_max_left _ _,fun L n hL hn hn' E hE => ?_⟩
  obtain ⟨hL₁',hL₂'⟩ := max_le_iff.mp hL
  have hL0 := one_pos.trans_le hL₁'
  have hn₁ : ρ*(b*L)^3 = d*L^3 := by unfold ρ;field_simp
  have hlow : ρ*(b*L)^3/2 ≤ n+1 := by rwa [hn₁]
  have hupp : (n+1:ℝ) ≤ 2*ρ*(b*L)^3 := by rwa [mul_assoc,hn₁,← mul_assoc]
  have hx := Normal.scaled_legal hv hb
  have heq : sectorMean (Normal.scaled v b) (b*L) (T/b^2) (n+1) E =
      sectorMean v L T (n+1) E := by
    funext F
    exact Dilate.average hb hv hx (Normal.scaled_law hb v) hL0 hT (n+1) _
  have hP : 2 * Surge.shock (b*L/C) ≤
      sectorMean (Normal.scaled v b) (b*L) (T/b^2) (n+1) E (fun _ => 1) := by
    rw [heq,Surge.shock,Real.div_rpow (by positivity) hC.le,show (b*L)^Surge.stretch / C^Surge.stretch / 16384 =
        (C^Surge.stretch * 16384)⁻¹ * (b*L)^Surge.stretch by ring]
    exact hE
  have hx' := h₂ n _ ((div_le_iff₀' hb).mp hL₂') hlow hupp E hP
  unfold sectorRanks at hx'
  rw [heq] at hx'
  exact hx'

end Bulk.Many
