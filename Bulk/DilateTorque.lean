module

public import Bulk.DilateBounds
public import Bulk.DilatePartition

/-! # Transporting finite-angle and directional estimates -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dilate

open MeasureTheory Module Set
open scoped ENNReal Pointwise

variable {b L t T ρ : ℝ} {n : ℕ} {v w : Space → ℝ≥0∞}

theorem rigidity (hb : 0 < b) (hv : IsRepulsive v) (hw : IsRepulsive w)
    (h : related b v w) (hL : 0 < L) (hT : 0 < T)
    {a : ℝ} (ho : twistBounds w (ρ / b^3) (b*L) (T/b^2) n a) :
    twistBounds v ρ L T n a := by
  intro z
  obtain ⟨hs,hf⟩ := ho z
  rw [response hb hv hw h hL hT] at hs
  refine ⟨hs,fun θ hθ => ?_⟩
  specialize hf θ hθ
  rw [twist hb hv hw h hL hT,partition hb hv hw h hL hT] at hf
  have hh := mul_le_mul_of_nonneg_left hf (sq_nonneg b)
  rwa [show b^2*(a*(ρ/b^3)*(b*L)*‖z‖^2*θ^2) = a*ρ*L*‖z‖^2*θ^2 by field_simp,
    ← mul_assoc,show b^2*(-(T/b^2)) = -T by field_simp] at hh

end Bulk.Dilate
