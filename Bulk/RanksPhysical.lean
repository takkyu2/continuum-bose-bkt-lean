module

public import Bulk.RanksModel
public import Bulk.LawsFull

/-! # Poisson–Dirichlet convergence with both distributions written out -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}
open MeasureTheory

lemma cycle_eq (π : Perm (Fin n)) : cycleFractions π = ranked π := by
  unfold cycleFractions ranked
  change rank _ = rank _
  apply congrArg rank
  funext C
  rw [mass_eq]
  simp only [mark,mul_ite,mul_one,mul_zero,← sum_filter,sum_const,nsmul_eq_mul,
    Fintype.card_fin,div_eq_mul_inv]

theorem result {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A ε : ℝ} (hA : 0 < A) (he : 0 < ε) :
    (∀ᵐ u ∂stickLaw, (∑' i, stickFractions u i) = 1) ∧
    ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      0 < T → T ≤ A*d → K ≤ Real.sqrt (strength v*d)*L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ F : (ℕ → ℝ) → ℝ, (∀ x, 0 ≤ F x ∧ F x ≤ 1) →
      (∀ x y, Summable (fun i => |x i - y i|) → |F x - F y| ≤ ∑' i, |x i - y i|) →
      |boseMean v L T (n+1) (fun π _ => F (cycleFractions π)) -
        (∫ u, F (stickFractions u) ∂stickLaw)| ≤ ε := by
  obtain ⟨D,K,hD,hK,h⟩ := converge hv hi hA he
  refine ⟨mass_one,D,K,hD,hK,fun d L T n hd hd' hl ht ha hb hn hn' F hF hLip => ?_⟩
  have hTest : Test F 1 := by
    refine ⟨zero_le_one,fun _ => hF _,?_⟩
    intro x y hx hy
    rw [one_mul]
    exact hLip x y (hx.diff hy)
  simp_rw [cycle_eq]
  exact h d L T n hd hd' hl ht ha hb hn hn' F hTest

end Bulk.PD
