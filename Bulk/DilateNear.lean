module

public import Bulk.DilateBounds
public import Bulk.Macro
public import Bulk.TwistRigidity

/-! # A common radius for all even shapes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dilate

open MeasureTheory Module Set
open scoped ENNReal Pointwise

variable {b L t T ρ : ℝ} {n : ℕ} {v w : Space → ℝ≥0∞}

theorem together (Θ : ℝ) (w : Space → ℝ≥0∞) (hw : Measurable w)
    (he : ∀ x, w (-x) = w x) (hb : ∀ x, w x ≤ 1) (hr : ∀ x, 1 < ‖x‖ → w x = 0)
    (hc : Local.near w Θ) :
    ∃ ρ₀ a d c s : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ 0 < d ∧ 0 < c ∧ 0 < s ∧
      ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      let v := fun x => ENNReal.ofReal (1/ρ) * w x
      ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
        ρ * L^3 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2 * ρ * L^3 →
        orderBounds v ρ L T n a d c ∧ twistBounds v ρ L T n s := by
  obtain ⟨ρ₁,a,d,c,h₁,ha,hd,hc',H⟩ := simultaneous_near w hw he hb hr Θ hc
  obtain ⟨ρ₂,s,h₂,hs,G⟩ := Vector.rigidity_near w hw he hb hr Θ hc
  refine ⟨max ρ₁ ρ₂,a,d,c,s,le_max_of_le_left h₁,ha,hd,hc',hs,fun ρ hρ T hT => ?_⟩
  obtain ⟨hρ₁,hρ₂⟩ := max_le_iff.mp hρ
  obtain ⟨L₁,hL₁,h⟩ := H ρ hρ₁ T hT
  obtain ⟨L₂,_,g⟩ := G ρ hρ₂ T hT
  refine ⟨max L₁ L₂,lt_max_of_lt_left hL₁,fun n L hL hn hn' => ?_⟩
  obtain ⟨hL₁',hL₂'⟩ := max_le_iff.mp hL
  exact ⟨h n L hL₁' hn hn',g n L hL₂' hn hn'⟩

end Bulk.Dilate
