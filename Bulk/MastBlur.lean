module

public import Bulk.MastReach

/-! # The enlarged Gaussian is controlled by the same local density observable -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Mast
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck Keel Basin Current Lagoon Hull
open Filter Topology Inlet Cane Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s d b x y u R A H B c δ θ C ε α η : ℝ}
    {n m j k r l : ℕ} {O : Fin m → Space} {p q o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

lemma blur_one (hL : 0 < L) (ht : 0 < t) (hR : 0 < R) (hr : 8*t ≤ R^2) (o q : Space) :
    (∫⁻ p, disk L (2*R) o p * hop L t q p ∂box L) ≤
      ENNReal.ofReal Cane.scale * influence L R o q := by
  by_cases he : Inside L (4*R) o q
  · have hh : 1 ≤ influence L R o q := by
      unfold influence;rw [disk,ite_eq_left he];exact le_max_left _ _
    have hs : 1 ≤ ENNReal.ofReal Cane.scale := by
      rw [ENNReal.one_le_ofReal,Cane.scale]
      have := Inlet.unit_pos
      exact le_add_of_nonneg_right (by positivity)
    refine le_trans (b:=∫⁻ p, hop L t q p ∂box L) (lintegral_mono fun p => ?_) ?_
    · unfold disk;split <;>simp
    exact (lintegral_hop hL ht q).le.trans (by simpa using mul_le_mul' hs hh)
  let K := ENNReal.ofReal Cane.scale * mix L R o q
  have hh (p : Space) : disk L (2*R) o p * hop L t q p ≤ K * hop L (2*t) q p := by
    by_cases hi : Inside L (2*R) o p
    · rw [disk,ite_eq_left hi,one_mul,hop,hop,pheat,pheat,← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum (plane_far ht hR hr hi he)
    simp [disk,hi]
  refine (lintegral_mono hh).trans ?_
  rw [lintegral_const_mul _ (by fun_prop),lintegral_hop hL (by positivity),mul_one]
  exact mul_le_mul_right (le_max_right _ _) _

lemma blur (hL : 0 < L) (ht : 0 < t) (hR : 0 < R) (hr : 8*t ≤ R^2) (O : Fin m → Space) (q : Space) :
    (∫⁻ p, roots L R O p * hop L t q p ∂box L) ≤
      ENNReal.ofReal Cane.scale * cloud L R O q := by
  unfold roots
  simp_rw [Finset.sum_mul]
  rw [lintegral_finsetSum _ (fun i _ => by fun_prop)]
  refine le_trans (sum_le_sum (fun i _ => blur_one hL ht hR hr (O i) q)) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_right (sum_influence _ _ _ _) _

lemma bound_point (ht : 0 < t) (hs : 0 ≤ s) (L R : ℝ) (O : Fin m → Space) (p q : Space) :
    Keel.test (Far L R s O) p q * hop L t p q ≤ ENNReal.ofReal (penalty t s) *
      (roots L R O p * hop L (2*t) q p + roots L R O q * hop L (2*t) q p) := by
  rw [← add_mul,mul_left_comm]
  unfold Keel.test Deck.flag
  split
  · rename_i h
    refine mul_le_mul' ?_ (large ht hs h.2)
    rcases h.1 with h|h
    · exact le_add_right (root h)
    exact le_add_left (root h)
  simp

end Bulk.Mast
