module

public import Bulk.ManyFixed
public import Bulk.SurgeLinear

/-! # Ranked cycles — Every winding up to a fixed fraction of the rescaled side supports macroscopic cycles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Many

open MeasureTheory Set Classical
open scoped ENNReal

open Pinned

theorem fixed_linear (r : ℕ) [NeZero r] {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A : ℝ} (hA : 0 < A) :
    ∃ d₀ u a : ℝ, 0 < d₀ ∧ 0 < u ∧ 0 < a ∧
    ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      let X := Real.sqrt (strength v*d)*L
      ∀ w : Fin 3 → ℤ, (∀ i, |(w i:ℝ)| ≤ a*X) →
        sectorRanks r v L T n {w} u := by
  obtain ⟨d₁,u,D,hd₁,hu,hD,hE⟩ := Many.fixed_rare r hv hi hA
  obtain ⟨d₂,a,c,C,hd₂,ha,hc,hC,hW⟩ := RelayShift.fixed_points hv hi hA
  refine ⟨min d₁ d₂,u,a,by positivity,hu,ha,fun d T hd hd' hT ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hd'
  obtain ⟨L₁,hL₁,hA⟩ := hE d T hd h₁ hT ht
  obtain ⟨L₂,_,hB⟩ := hW d T hd h₂ hT ht
  let b := Real.sqrt (strength v*d)
  let H := 1+d/(b*T)
  have hb : 0 < b := by unfold b;positivity
  refine ⟨max (max L₁ L₂) (max 1 (((2/c+C*H+3+C*a^2)/D)^22)/b),
    hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)),fun L n hL hl hn w hw => ?_⟩
  obtain ⟨hf,hx⟩ := max_le_iff.mp hL
  obtain ⟨hl₁,hl₂⟩ := max_le_iff.mp hf
  obtain ⟨hX,hdX⟩ := max_le_iff.mp ((div_le_iff₀' hb).mp hx)
  refine hA L n hl₁ hl hn {w} ?_
  rw [one_sector]
  refine (absorption hD hc hC (show 0 ≤ H by unfold H;positivity) hX hdX).trans ?_
  exact hB L n hl₂ hl hn (a*(b*L)) (mul_nonneg ha.le (zero_le_one.trans hX)) le_rfl w hw

end Bulk.Many
