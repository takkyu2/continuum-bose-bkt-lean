module

public import Bulk.PackingCycles
public import Bulk.GapPhysical

/-! # Uniform macroscopic cycles for a fixed interaction -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gap

open MeasureTheory Set
open scoped ENNReal



open BoseGas2D.Gas (orbit)

lemma height {v : Space → ℝ≥0∞} {b I d M : ℝ}
    (hm : ∀ x, v x ≤ ENNReal.ofReal M) (hb : 0 < b) (he : b^2=I*d) :
    ∀ x, Normal.scaled v b x ≤ ENNReal.ofReal (M*I^2*(d/b^3)^2) := by
  intro x
  have h1 : (b^2)⁻¹*M=M*I^2*(d/b^3)^2 := by
    field_simp
    linear_combination M*(b^2+I*d)*he
  rw [Normal.scaled,← h1,ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl (hm _)

theorem fixed_exchange {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A : ℝ} (hA : 0 < A) :
    ∃ d₀ a c u : ℝ, 0 < d₀ ∧ 0 < a ∧ 0 < c ∧ 0 < u ∧
    ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      orderBounds v d L T n (a*Real.sqrt d/2) c u ∧
      twistBounds v d L T n (a*Real.sqrt d) := by
  obtain ⟨d₁,a,c,hd₁,ha,hc,hord⟩ := fixed_order hv hi hA
  obtain ⟨ω,R,hv'⟩ := Dense.portion hv hi
  let I := strength v
  have hI : 0 < I := hi
  have hr : 0 < R/I := div_pos hv'.radius hI
  obtain ⟨M,hM,hm⟩ := hv.bounded
  obtain ⟨D,u,L₂,hD,hu,hL₂,hcyc⟩ := packed_cycles (A/I) (by positivity : 0 < M*I^2) hr hv'.fraction
  obtain ⟨d₀,hd₀,hs⟩ := narrow_physical hv' D (one_pos.trans_le hD)
  refine ⟨min d₀ d₁,a,c,u,by positivity,ha,hc,hu,fun d T hd hd' hT hT' => ?_⟩
  obtain ⟨hd₀',hd₁'⟩ := le_min_iff.mp hd'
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
  obtain ⟨L₁,hL₁,h₁⟩ := hord d T hd hd₁' hT hT'
  have h₂ := hcyc ρ hρ₀ _ hnar (height hm hb he) _ ht
  refine ⟨max L₁ (L₂/b),lt_max_of_lt_left hL₁,fun L n hL hn hn' => ?_⟩
  obtain ⟨hL₁',hL₂'⟩ := max_le_iff.mp hL
  have hL0 := hL₁.trans_le hL₁'
  have hn₁ : ρ*(b*L)^3 = d*L^3 := by unfold ρ;field_simp
  have hlow : ρ*(b*L)^3/2 ≤ n+1 := by rwa [hn₁]
  have hupp : (n+1:ℝ) ≤ 2*ρ*(b*L)^3 := by rwa [mul_assoc,hn₁,← mul_assoc]
  have hx := Normal.scaled_legal hv hb
  have ht' := h₂ n _ ((div_le_iff₀' hb).mp hL₂') hlow hupp
  rw [pairProbability,tagMean,
    Dilate.average hb hv hx (Normal.scaled_law hb v) hL0 hT,
    Dilate.average hb hv hx (Normal.scaled_law hb v) hL0 hT,
    Dilate.average hb hv hx (Normal.scaled_law hb v) hL0 hT] at ht'
  obtain ⟨hz,hf,htw,hγ,h0,hN⟩ := h₁ L n hL₁' hn hn'
  refine ⟨⟨hz,hf,hγ,?_,hN,?_,ht'.2⟩,htw⟩
  · norm_num;exact h0
  · norm_num;exact ht'.1

end Bulk.Gap
