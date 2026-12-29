module

public import Bulk.PinnedOnce
public import Bulk.TurnBound

/-! # Recovering raw real sums at the dyadic approximation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pinned

open MeasureTheory Set Classical Block Route Survive Turn
open scoped ENNReal Nat
open Bulk.Cubic (Vertex)
open Cut Limit

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}
variable [NeZero X.N] {W : Mix n j} (D : Event)
    (hv : Measurable X.v) (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (W G))

include hv hw

lemma trace_mass (h : Good X H j) (hα : 0 ≤ X.α) (hα' : X.α ≤ 1)
    (hT : 0 < T) (hj : 2*(j+1) ≤ J) (hh : X.h = 1/T/((J:ℝ)+1))
    {F : Perm (Fin n) → ℝ} (hF : ∀ π, 0 ≤ F π) :
    ∑ π, ptrace D X W T J π ∅ * ENNReal.ofReal (F π) =
      ENNReal.ofReal (mass D X.L (gridKernel (energy X.v X.L X.m) X.h J) F) := by
  have hk := isDominated_gridKernel (ι := Fin n) hv X.L (one_div_pos.mpr hT) X.m J
  rw [← hh] at hk
  rw [mass,ENNReal.ofReal_sum_of_nonneg (fun π _ => mul_nonneg (hF π) (weight_nn D X.L hk π))]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [empty D hv hw h hα hα' hT hj hh,ENNReal.ofReal_mul (hF π),mul_comm]

lemma trace_total (h : Good X H j) (hα : 0 ≤ X.α) (hα' : X.α ≤ 1)
    (hT : 0 < T) (hj : 2*(j+1) ≤ J) (hh : X.h = 1/T/((J:ℝ)+1)) :
    ∑ π, ptrace D X W T J π ∅ =
      ENNReal.ofReal (mass D X.L (gridKernel (energy X.v X.L X.m) X.h J)
        (fun _ : Perm (Fin n) => 1)) := by
  simpa only [ENNReal.ofReal_one,mul_one] using trace_mass D hv hw h hα hα' hT hj hh
    (F := fun _ => 1) (fun _ => zero_le_one)

omit hv hw in
lemma all_events (X : Par) [NeZero X.N] (W : Mix n j) (T : ℝ) (J : ℕ) :
    ptrace Set.univ X W T J = Turn.trace X W T J := by
  funext π V
  simp only [ptrace,pchain,keep,Set.mem_univ,ite_true,one_mul,Turn.trace,chain]

omit hv in
lemma grid_total (h : Good X H j) (hx : IsRepulsive X.v) (hα : 0 ≤ X.α) (hα' : X.α ≤ 1)
    (hT : 0 < T) (hj : 2*(j+1) ≤ J) (hh : X.h = 1/T/((J:ℝ)+1)) :
    (n ! : ℝ≥0∞) * gridPart X.v X.L T X.m J n =
      ENNReal.ofReal (mass Set.univ X.L (gridKernel (energy X.v X.L X.m) X.h J)
        (fun _ : Perm (Fin n) => 1)) := by
  have hN : 0 < X.N := NeZero.pos _
  have hL : 0 < X.L := by unfold Par.L;have := h.side; positivity
  have hZ : gridPart X.v X.L T X.m J n = torusPart X.v X.L T X.m J n :=
    part_planeLegs_eq _ hx.measurable hL (by positivity) _ _ _
  have hz := z_trace hx.measurable hw h hα hα' hT hj hh (fun _ => 1)
  simp only [Tag.z_const hx.measurable hT, ← hZ, ENNReal.ofReal_one, mul_one, one_mul] at hz
  rw [← trace_total Set.univ hx.measurable hw h hα hα' hT hj hh,all_events,hz]

end Bulk.Pinned
