module

public import Bulk.DensePhysical

/-! # Bounds on the rescaled interaction for all large cutoffs -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gap

open MeasureTheory Set Classical
open scoped ENNReal
open Unfold
variable {v : Space → ℝ≥0∞} {L h s t u ζ δ B ρ : ℝ} {m n j : ℕ} {a a' z z' : Space}


structure Narrow (v : Space → ℝ≥0∞) (ρ C ω : ℝ) : Prop where
  range : ∀ x, C/ρ < ‖x‖ → v x = 0
  kernels : ∃ m₀ : ℕ, ∀ m ≥ m₀, Dense.KernelTest v ρ ω m

lemma Narrow.rep {C ω : ℝ} (h : Narrow v ρ C ω) : IsRepulsive v := by
  obtain ⟨m,hm⟩ := h.kernels
  exact (hm m le_rfl).rep

lemma narrow_physical {R ω : ℝ} (h : Dense.Portion v R ω) (D : ℝ) (hD : 0 < D) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      let b := √(strength v * r)
      let ρ := r/b^3
      D ≤ ρ ∧ 0 < b ∧ Narrow (Normal.scaled v b) ρ (R/strength v) ω := by
  obtain ⟨r₀,h₀,hv⟩ := h.densities D hD
  refine ⟨r₀,h₀,fun r hr hr' => ?_⟩
  let b := √(strength v*r)
  obtain ⟨hd,hb,hk⟩ := hv r hr hr'
  refine ⟨hd,hb,?_,hk⟩
  have hi := h.pos
  have he : b^2 = strength v*r := Real.sq_sqrt (by positivity)
  intro x hx
  have he' : R/strength v/(r/b^3) = b*R := by
    field_simp
    linear_combination b*R*he
  exact h.scaled_range hb _ (by rwa [he'] at hx)

end Bulk.Gap
