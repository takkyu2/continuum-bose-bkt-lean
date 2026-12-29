module

public import Bulk.TurnChain
public import Bulk.LimitLower

/-! # Passing a lower bound on a permutation statistic to continuous time -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}
open Cut Limit


open Tag

theorem lower_from (m₀ : ℕ) {v : Space → ℝ≥0∞} {L c : ℝ} (hv : IsRepulsive v)
    (hL : 0 < L) (hT : 0 < T) (hc : 0 ≤ c)
    {F : Perm (Fin n) → ℝ} (hF : ∀ π, 0 ≤ F π)
    (h : ∀ l : ℕ, m₀ ≤ l → ∃ P₀ : ℕ, ∀ P ≥ P₀,
      Tag.z v L T l (2^P-1) (n := n) (fun _ => c) ≤ Tag.z v L T l (2^P-1) F) :
    c ≤ boseMean v L T n (fun π _ => F π) := by
  have ht : 0 < 1/T := one_div_pos.2 hT
  rw [← Tag.mean_const hv hL hT n c,mean_eq,mean_eq]
  refine div_le_div_of_nonneg_right ?_ (Tag.partition_pos hv hL hT n).le
  refine sub_nonneg.mp (LimitLower.nonneg_of_dyadic_from m₀ hv.measurable L ht
    (F := fun K => Tag.mass L K F - Tag.mass L K (fun _ => c))
    (fun _ _ hK hlim => (tendsto_mass hL ht F hK hlim).sub
      (tendsto_mass hL ht (fun _ => c) hK hlim)) ?_)
  intro l hl
  obtain ⟨P₀,hp⟩ := h l hl
  refine ⟨P₀,fun P hP => sub_nonneg.mpr ?_⟩
  have he := hp P hP
  unfold Tag.z at he
  rw [grid_mass hv.measurable hL hT _ _ (fun _ => hc), grid_mass hv.measurable hL hT _ _ hF] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mass_nonneg (isDominated_gridKernel hv.measurable L ht l _) hF)).mp he

theorem lower {v : Space → ℝ≥0∞} {L c : ℝ} (hv : IsRepulsive v)
    (hL : 0 < L) (hT : 0 < T) (hc : 0 ≤ c)
    {F : Perm (Fin n) → ℝ} (hF : ∀ π, 0 ≤ F π)
    (h : ∀ l : ℕ, 1 ≤ l → ∃ P₀ : ℕ, ∀ P ≥ P₀,
      Tag.z v L T l (2^P-1) (n := n) (fun _ => c) ≤ Tag.z v L T l (2^P-1) F) :
    c ≤ boseMean v L T n (fun π _ => F π) :=
  lower_from 1 hv hL hT hc hF h

end Bulk.Turn
