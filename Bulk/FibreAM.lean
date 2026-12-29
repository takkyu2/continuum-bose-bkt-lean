module

public import Bulk.FibreBose

/-! # Off-diagonal sector kernels are controlled by diagonal zero-sector densities -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


lemma twice (a b : ℝ≥0∞) : 2*(a*b) ≤ a*a+b*b := by
  rcases le_total a b with h|h
  · obtain ⟨u,hu⟩ := exists_add_of_le h
    rw [hu]
    exact le_of_le_of_eq (le_add_of_nonneg_right (zero_le (a := u * u))) (by ring)
  · obtain ⟨u,hu⟩ := exists_add_of_le h
    rw [hu]
    exact le_of_le_of_eq (le_add_of_nonneg_right (zero_le (a := u * u))) (by ring)

lemma shifted (w : Wind) (a b : Wind → ℝ≥0∞) :
    2 * (∑' x, b x * a (w+x)) ≤ (∑' x, a x * a x) + ∑' x, b x * b x := by
  have h : (∑' x, a (w+x) * a (w+x)) = ∑' x, a x * a x :=
    (Equiv.addLeft w).tsum_eq (fun x => a x * a x)
  rw [← h,← tsum_add,← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun x => by rw [mul_comm (b x) (a _)]; exact twice _ _

set_option maxHeartbeats 600000 in
lemma sym_am (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (w : Wind) (X Y : Fin n → Space) :
    2 * sym v L t w X Y ≤ sym v L t 0 X X + sym v L t 0 Y Y := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ t = 2 * s := ⟨t / 2, by positivity, by ring⟩
  have hF := Cut.isFold_move hL n
  have hm (x : Wind) : Measurable fun Z => sym v L s x X Z :=
    Cut.IsInvariantKernel.measurable_right (sym_meas hv hL hs x) X
  have hxx : Measurable fun Z => ∑' x, sym v L s x X Z * sym v L s x X Z :=
    Measurable.tsum fun x => (hm x).mul (hm x)
  rw [← ENNReal.mul_le_mul_iff_right hF.ne_zero hF.ne_top,mul_left_comm,mul_add,
    gram_sym hv hL hs,gram_sym hv hL hs,gram_sym hv hL hs]
  simp only [zero_add]
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,← lintegral_add_left hxx]
  exact lintegral_mono fun Z => shifted w (fun x => sym v L s x X Z) (fun x => sym v L s x Y Z)

end Bulk.Half.Fibre
