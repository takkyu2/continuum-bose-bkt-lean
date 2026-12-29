module

public import Bulk.TwistBounds
public import Bulk.TwistRigid

/-! # Directional stiffness uniformly bounded away from zero -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

open Filter Topology

theorem near (z : Space) : ∀ᶠ θ in 𝓝 (0:ℝ), ∀ i, |θ * z i| ≤ Real.pi := by
  refine eventually_all.mpr fun i => ?_
  have ht : ContinuousAt (fun θ : ℝ => |θ * z i|) 0 := by fun_prop
  exact ht.eventually (ge_mem_nhds (by simpa using Real.pi_pos))

theorem lower_capped (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Space)
    {a ρ H : ℝ} (hH : 0 < H) (ha : 0 < a) (hn : (n+1:ℝ) ≤ 2 * ρ * L ^ 3)
    (h : ∀ θ, (∀ i, |θ * z i| ≤ Real.pi) → min H (a * ρ * L * ‖z‖ ^ 2 * θ ^ 2) ≤
      -T * Real.log ((twistedZ v L T (n+1) z θ).re / (partitionFunction v L T (n+1) 0).re)) :
    a/2 * ‖z‖ ^ 2 ≤ stiffness v L T (n+1) z := by
  obtain ⟨h₀,h₀',hc,_⟩ := smooth hv hL hT (n+1) z
  obtain ⟨h₁,h₁',hc',he⟩ := quad_data (a*ρ*L*‖z‖^2)
  have ht : ContinuousAt (fun θ : ℝ => a * ρ * L * ‖z‖ ^ 2 * θ ^ 2) 0 := by fun_prop
  have hev : ∀ᶠ θ in 𝓝 (0:ℝ), a * ρ * L * ‖z‖ ^ 2 * θ ^ 2 ≤ H :=
    ht.eventually (ge_mem_nhds (by simpa using hH))
  have hb := bound_order h₁ h₁' h₀ h₀' (hc'.trans hc.symm)
    (((near z).and hev).mono fun θ hθ => by
      rw [change_eq hv hL hT]
      simpa [quad,min_eq_right hθ.2] using h θ hθ.1)
  rw [he] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ L^2 / (2*↑(n+1:ℕ))))
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg ‖z‖)]

theorem lower (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Space)
    {a ρ : ℝ} (ha : 0 < a) (hn : (n+1:ℝ) ≤ 2 * ρ * L ^ 3)
    (h : ∀ θ, (∀ i, |θ * z i| ≤ Real.pi) → a * ρ * L * ‖z‖ ^ 2 * θ ^ 2 ≤
      -T * Real.log ((twistedZ v L T (n+1) z θ).re / (partitionFunction v L T (n+1) 0).re)) :
    a/2 * ‖z‖ ^ 2 ≤ stiffness v L T (n+1) z := by
  exact lower_capped hv hL hT n z one_pos ha hn
    (fun θ hθ => (min_le_right _ _).trans (h θ hθ))

end Bulk.Vector
