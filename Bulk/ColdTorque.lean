module

public import Bulk.DilateTorque

/-! # Rescaling a capped free energy estimate and its curvature -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gap

open MeasureTheory Set
open scoped ENNReal
variable {ρ L T S a b : ℝ} {n : ℕ} {v w : Space → ℝ≥0∞}

def capped (v : Space → ℝ≥0∞) (ρ L T : ℝ) (n : ℕ) (a H : ℝ) :=
  ∀ z, a/2 * ‖z‖ ^ 2 ≤ stiffness v L T (n+1) z ∧
    ∀ θ, (∀ i, |θ*z i| ≤ Real.pi) →
      min H (a * ρ * L * ‖z‖ ^ 2 * θ ^ 2) ≤
        -T * Real.log ((twistedZ v L T (n+1) z θ).re / (partitionFunction v L T (n+1) 0).re)

lemma torque (hb : 0 < b) (hv : IsRepulsive v) (hw : IsRepulsive w)
    (h : Dilate.related b v w) (hL : 0 < L) (hT : 0 < T)
    (ho : capped w (ρ / b^3) (b*L) (T/b^2) n a (S*(b*L)*(T/b^2))) :
    capped v ρ L T n a (S*b*L*T) := by
  intro z
  obtain ⟨hs,hf⟩ := ho z
  rw [Dilate.response hb hv hw h hL hT] at hs
  refine ⟨hs,fun θ hθ => ?_⟩
  specialize hf θ hθ
  rw [Dilate.twist hb hv hw h hL hT,Dilate.partition hb hv hw h hL hT] at hf
  have hh := mul_le_mul_of_nonneg_left hf (sq_nonneg b)
  rwa [mul_min_of_nonneg _ _ (sq_nonneg b),
    show b^2*(S*(b*L)*(T/b^2)) = S*b*L*T by field_simp,
    show b^2*(a*(ρ/b^3)*(b*L)*‖z‖^2*θ^2) = a*ρ*L*‖z‖^2*θ^2 by field_simp,
    ← mul_assoc,show b^2*(-(T/b^2)) = -T by field_simp] at hh

lemma fraction_of_cap (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : capped v ρ L T n a S) :
    a/2 ≤ superfluidFraction v L T (n+1) := by
  rw [Dilate.first hv hL hT]
  have h1 := (h (WithLp.toLp 2 ![1,0,0])).1
  norm_num [Unfold.norm_sq_plane] at h1
  exact h1

end Bulk.Gap
