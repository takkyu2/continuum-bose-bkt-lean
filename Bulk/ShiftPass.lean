module

public import Bulk.ShiftGrid
public import Bulk.TwistPass

/-! # Remove the fine time mesh and then the interaction cap -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Classical
open scoped ENNReal
open Bulk.Cut

open Bulk.Vector Bulk.Limit Bulk.Block
variable {v : Space → ℝ≥0∞} {L T : ℝ} {n m j r : ℕ}
open scoped Nat

lemma pass_price {J D : ℝ} {z : Space} {w : Fin 3 → ℤ} (hJ : 0 ≤ J) (m₀ : ℕ)
    (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    (h : ∀ m : ℕ, m₀ ≤ m → ∃ p₀ : ℕ, ∀ p ≥ p₀,
      ENNReal.ofReal (share/2) * diagonal v L T m (2^p-1) n (fun _ => 1) ≤
        diagonal v L T m (2^p-1) n (fun u => price z w D J (projected z u))) :
    share/2 * (partitionFunction v L T n 0).re ≤
      closedSum L n (fun u => price z w D J (projected z u)) (planeKernel v L (1/T)) := by
  have ht := one_div_pos.mpr hT
  let f := fun u : Fin n → Fin 3 → ℤ => price z w D J (projected z u)
  have hf : ∀ u, 0 ≤ f u := fun u => price_nn hJ _
  have hf' : IsWeight f := by
    refine ⟨1+J,by positivity,fun u => ?_⟩
    rw [abs_of_nonneg (hf _)]
    exact (price_le hJ _).trans (le_mul_of_one_le_right (by positivity) (one_le_windFactor u))
  let F := fun K => closedSum L n f K - share/2 * closedSum L n (fun _ => 1) K
  rw [partitionFunction_zero hv hL hT,Complex.ofReal_re,← sub_nonneg]
  refine LimitLower.nonneg_of_dyadic_from m₀ hv L ht (F:=F) ?_ ?_
  · intro Ks K hK hlim
    exact (tendsto_closedSum hL ht hf' hK hlim).sub
      ((tendsto_closedSum hL ht isWeight_one hK hlim).const_mul _)
  intro m hm
  obtain ⟨p₀,hp₀⟩ := h m hm
  refine ⟨p₀, fun p hp => sub_nonneg.mpr ?_⟩
  have hn : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hk := isDominated_gridKernel (ι := Fin n) hv L ht m (2^p-1)
  refine (ENNReal.ofReal_le_ofReal_iff (closedSum_nonneg hk hf)).mp ?_
  rw [ENNReal.ofReal_mul (half_pos share_pos).le,
    ← ENNReal.mul_le_mul_iff_right hn (ENNReal.natCast_ne_top _),
    mul_left_comm (n ! : ℝ≥0∞) (ENNReal.ofReal (share/2))]
  have H := hp₀ p hp
  rw [diagonal_eq hv hL hT m _ isWeight_one (fun _ => zero_le_one),
    diagonal_eq hv hL hT m _ hf' hf] at H
  exact H

end Bulk.RelayShift
