module

public import Bulk.FibreBase

/-! # Convolution and cyclicity at each fixed winding -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


lemma slice_mul (hL : 0 < L) (hg : Periodic L G) (hr : Periodic L R)
    (w : Wind) (X Y : Fin n → Space) :
    (slice L (G*R) w).1 X Y = ∑' x, (slice L G x * slice L R (w-x)).1 X Y := by
  have h := fold_chain (shift_fold hL n) hg.inv hr.inv (Chessboard.mul_apply G R) X Y
    (fun g => pick w (∑ i, g.toAdd i))
  rw [one_mul] at h
  have hh : (slice L (G*R) w).1 X Y =
      ∫⁻ Z, ∑' k : Lifts n, R.1 Z (addLift L k Y) *
        ∑' a : Lifts n, G.1 X (addLift L a Z) * pick w (∑ i, (a i + k i)) ∂confM (box L) n := h
  rw [hh]
  simp only [Chessboard.mul_apply]
  have hm (x) : Measurable fun Z => (slice L G x).1 X Z * (slice L R (w-x)).1 Z Y :=
    ((slice L G x).measurable_comp measurable_const measurable_id).mul
      ((slice L R (w-x)).measurable_comp measurable_id measurable_const)
  rw [← lintegral_tsum fun x => (hm x).aemeasurable]
  refine lintegral_congr fun Z => ?_
  simp only [sum_add_distrib]
  exact split w (fun a => G.1 X (addLift L a Z)) (fun b => R.1 Z (addLift L b Y))

lemma mul_mass (hL : 0 < L) (hg : Periodic L G) (hr : Periodic L R) (w : Wind) :
    mass L w (G*R) = ∑' x, tr (slice L G x * slice L R (w-x)) := by
  have hm (x) (π : Perm (Fin n)) : Measurable fun X =>
      (slice L G x * slice L R (w-x)).1 X (X ∘ π) :=
    (slice L G x * slice L R (w-x)).measurable_comp measurable_id (measurable_relabel π measurable_id)
  unfold mass tr
  simp_rw [slice_mul hL hg hr,lintegral_tsum fun x => (hm x _).aemeasurable]
  rw [ENNReal.tsum_mul_left,order_sum]

lemma rotate (hL : 0 < L) (hg : Periodic L G) (hr : Periodic L R) (hi : Invariant R)
    (w : Wind) : mass L w (G*R) = mass L w (R*G) := by
  rw [mul_mass hL hg hr,mul_mass hL hr hg,← (Equiv.subLeft w).tsum_eq
    (fun x => tr (slice L R x * slice L G (w-x)))]
  exact tsum_congr fun x => by simp [tr_rotate (inv_slice hi _)]

end Bulk.Half.Fibre
