module

public import Bulk.DunePayment
public import Bulk.DuneRefund

/-! # Uniform numerical choices depending only on the fixed potential and upper bounds -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dune
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Half Lagoon Inlet Rivulet Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {o : Space} {L T s t h a b c d ε R x y z : ℝ}
    {C D A H B δ θ α u d₀ : ℝ} {n j k m i q N : ℕ} {U V K M : ℝ≥0∞}

variable {Λ : ℝ}

structure Margins (v : Space → ℝ≥0∞) (δ H A D C u ε Λ θ : ℝ) : Prop where
  scale : 0 < D
  sum : 0 < C
  goal : 0 < u
  error : 3*D*Real.exp (2*A) ≤ C
  margin : tariff v δ*(u+ε*C) ≤ 1/2
  span : Span δ H ε Λ
  small : 0 < θ
  one : θ ≤ 1
  cold : critical*θ ≤ 1/4
  fee : factor v*θ ≤ 2*δ
  cap : 2*D*width Λ^3*θ ≤ 1

lemma prepare (hi : 0 < strength v) (hδ : 0 < δ) (hD : 0 < D) (H A : ℝ) :
    ∃ C u ε Λ θ, Margins v δ H A D C u ε Λ θ := by
  let C := 3*D*Real.exp (2*A)
  let u := 1/(4*tariff v δ)
  let ε := u/C
  have hC : 0 < C := by unfold C;positivity
  have ha := tariff_pos hi hδ
  have hu : 0 < u := by unfold u;positivity
  obtain ⟨Λ,h⟩ := span_exists hδ (show 0 < ε by unfold ε;positivity) H
  have hw := width_pos h.one
  have hp := factor_pos hi
  have hc := critical_pos
  let θ := min (min 1 ((1/4)/critical)) (min (2*δ/factor v) (1/(2*D*width Λ^3)))
  have ht : 0 < θ := by unfold θ;positivity
  have h₁ : θ ≤ 1 ∧ θ ≤ ((1/4)/critical) := le_min_iff.mp (show θ ≤ min 1 ((1/4)/critical) from min_le_left _ _)
  have h₂ : θ ≤ 2*δ/factor v ∧ θ ≤ 1/(2*D*width Λ^3) := le_min_iff.mp (show θ ≤ min (2*δ/factor v) (1/(2*D*width Λ^3)) from min_le_right _ _)
  refine ⟨C,u,ε,Λ,θ,hD,hC,hu,le_rfl,?_,h,ht,h₁.1,?_,?_,?_⟩
  · unfold ε u
    rw [div_mul_cancel₀ _ hC.ne']
    field_simp <;> linarith
  · rw [mul_comm]; exact (le_div_iff₀ hc).mp h₁.2
  · rw [mul_comm]; exact (le_div_iff₀ hp).mp h₂.1
  rw [mul_comm _ θ]; exact (le_div_iff₀ (by positivity)).mp h₂.2

end Bulk.Dune
