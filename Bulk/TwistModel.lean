module

public import Bulk.Model

/-! # Winding in a general direction -/

@[expose] public section
noncomputable section

open Equiv
open scoped ENNReal
namespace Bulk



/-- Projection of the total winding on a real vector. -/
def projected {n : ℕ} (z : Space) (u : Fin n → Fin 3 → ℤ) : ℝ :=
  ∑ k, z k * ∑ i, (u i k : ℝ)

/-- Canonical trace with total twist θz, summed over lifts. -/
def twistedZ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (z : Space) (θ : ℝ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 3 → ℤ,
    Complex.exp (Complex.I * (-(θ * projected z u) : ℝ)) *
      (liftTrace v L T π u : ℂ)

/-- Stiffness as a quadratic form in the direction z. -/
def stiffness (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (z : Space) : ℝ :=
  L ^ 2 / ((2:ℕ) * (n:ℝ)) * iteratedDeriv 2 (fun θ => -T * Real.log (twistedZ v L T n z θ).re) 0

end Bulk
