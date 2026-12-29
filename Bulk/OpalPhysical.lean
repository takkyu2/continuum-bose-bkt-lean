module

public import Bulk.OpalRank

/-! # Poisson–Dirichlet limit at each central value of the total winding -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Opal
open MeasureTheory Set Classical Wire Agate Half Half.Flux Half.Fibre
open BoseGas2D.Gas (orbit)
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T A H ε η δ z h c M : ℝ} {n k : ℕ} {w : Wind}
variable {J : Type} [Fintype J] [DecidableEq J]

theorem physical {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A H ε : ℝ} (hA : 0 < A) (hH : 0 < H) (he : 0 < ε) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ w : Fin 3 → ℤ, (∀ i, |(w i:ℝ)| ≤ H*Real.sqrt (d*L/T)) → 0 < windProb v L T (n+1) w ∧
      ∀ F : (ℕ → ℝ) → ℝ, (∀ x, 0 ≤ F x ∧ F x ≤ 1) →
      (∀ x y, Summable (fun i => |x i - y i|) → |F x - F y| ≤ ∑' i, |x i - y i|) →
      |sectorMean v L T (n+1) {w} (fun π => F (cycleFractions π)) / windProb v L T (n+1) w -
        (∫ u, F (stickFractions u) ∂stickLaw)| ≤ ε := by
  obtain ⟨D,hD,h⟩ := ranks hv hi hA hH he
  refine ⟨D,hD,fun d T hd hd' ht ht' => ?_⟩
  obtain ⟨P,hP,hp⟩ := h d T hd hd' ht ht'
  refine ⟨P,hP,fun L n hl hn hn' w hw => ?_⟩
  obtain ⟨hw',hu⟩ := hp L n hl hn hn' w hw
  refine ⟨hw',fun F hF hLip => ?_⟩
  have hTest : PD.Test F 1 := by
    refine ⟨zero_le_one,fun _ => hF _,?_⟩
    intro x y hx hy
    rw [one_mul]
    exact hLip x y (hx.diff hy)
  simp_rw [PD.cycle_eq]
  exact hu F hTest

end Bulk.Opal
