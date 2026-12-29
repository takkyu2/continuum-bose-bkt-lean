module

public import Bulk.TurnCompose

/-! # The empty flag event gives the exact permutation sector -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}
open Cut Limit

variable [NeZero X.N] {W : Mix n j}
    (hv : Measurable X.v) (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (W G))

include hv hw


open BoseGas2D.Gas.Tag (sector)

lemma trace_empty (h : Good X H j) (hα : 0 ≤ X.α) (hα' : X.α ≤ 1)
    (hT : 0 < T) (hj : 2*(j+1) ≤ J) (hh : X.h = 1/T/((J:ℝ)+1)) (π : Perm (Fin n)) :
    trace X W T J π ∅ = sector (cellLegs X.L J) (legKernel (periodicHeat X.L X.h))
      (legEnergy X.v X.L X.h X.m) π := by
  have hhN : 0 < X.N := NeZero.pos _
  have hL : 0 < X.L := by unfold Par.L; have := h.side;positivity
  have := isFiniteMeasure_cellVol hL n
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have he := (isFrame_closed hL n π).tsum_lintegral (isDominated_gridKernel hv X.L ht X.m J)
    hL ht isWeight_one fun _ => zero_le_one
  simp only [one_mul, ENNReal.ofReal_one, mul_one] at he
  have hm (u : Images n) : Measurable fun A : Place n =>
      ENNReal.ofReal (gridKernel (energy X.v X.L X.m) X.h J A (move X.L (⟨π,u⟩ : Move n) A)) :=
    (measurable_ofReal_gridKernel (Unfold.measurable_energy hv X.L X.m) _ _).comp
      (measurable_id.prodMk (measurable_move _ _))
  simp_rw [trace,cutFlags_empty h hv hw hα hα',once hv hT hj hh]
  rw [lintegral_tsum fun u => (hm u).aemeasurable,hh,Tag.grid_sector hv hL hT]
  exact he

open scoped Nat

lemma z_trace (h : Good X H j) (hα : 0 ≤ X.α) (hα' : X.α ≤ 1)
    (hT : 0 < T) (hj : 2*(j+1) ≤ J) (hh : X.h = 1/T/((J:ℝ)+1)) (F : Perm (Fin n) → ℝ) :
    ∑ π, trace X W T J π ∅ * ENNReal.ofReal (F π) = (n ! : ℝ≥0∞) * Tag.z X.v X.L T X.m J F := by
  have hn : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [Tag.z,← mul_assoc,ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top _),one_mul]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [trace_empty hv hw h hα hα' hT hj hh,hh,mul_comm]

end Bulk.Turn
