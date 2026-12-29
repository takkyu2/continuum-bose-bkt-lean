module

public import Bulk.CoveBreak

/-! # Cancelling the factorials before iterating the interacting pair inequality -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

open Half Surf

def send (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (x : Space) (f : Space → ℝ≥0∞) :=
  ∫⁻ z in cell L, ∫⁻ u in cell L, couple hv hL ht x z u * f u

theorem two (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x y : Space) :
    Dens v L T (n+2) x y ≤
      hop L (1/T) x y * Z v L T (n+2) + hop L (1/T + 1/T) x y * Z v L T (n+1) +
        send hv hL (one_div_pos.mpr hT) x (fun u => Dens v L T n u y) := by
  have ht := one_div_pos.mpr hT
  have hs := first_stable hv hL ht (n+2) x
  have hm := first_nice hv hL ht (n+2) x
  have hx : Measurable fun z => hop L (1/T) x z * hop L (1/T) z y := by fun_prop
  rw [← first_val hv hL hT, divide hs hm, add_assoc (hop _ _ _ _ * _)]
  refine add_le_add (shut_one hv hL hT _ _ _) ?_
  rw [← lintegral_hop_mul_hop hL ht ht,← lintegral_mul_const _ hx,send,
    ← lintegral_add_left (show Measurable (fun a => hop L (1/T) x a * hop L (1/T) a y * Z v L T (n+1)) by fun_prop)]
  refine lintegral_mono fun z => ?_
  rw [divide (hs.next z) (hm.next z)]
  exact add_le_add (shut_two hv hL hT _ _ _ _) (lintegral_mono fun u =>
    pass_two hv hL hT _ _ _ _ _)

end Bulk.Cove
