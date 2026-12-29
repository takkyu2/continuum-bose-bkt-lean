module

public import Bulk.BrookAlong
public import Bulk.BrookPay

/-! # The expected self-interaction for each pair on the confined walk -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Brook
open MeasureTheory Metric Chessboard RareArms Cove LoopBounds Filter Topology
open scoped ENNReal Nat
variable {μ : Measure Space} [SigmaFinite μ] {A : Ker μ} {x y z o : Space}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V B : ℝ≥0∞}
    {v : Space → ℝ≥0∞}
open BoseGas2D.Gas (links pairSum)
open BoseGas2D.Gas.LoopBounds
open Kernel Limit
variable (f : Fit p s h)
include f

lemma Fit.ordered (hv : IsRepulsive v) (hL : 0 < L) (hc : ball o (radius s) ⊆ cell L)
    (hT : 0 < T) (he : j+1 = 2*r) (ht : 2*(r:ℝ)*h = 1/T) (m : ℕ)
    (hn : 4*p ≤ k*r) (a b : Fin k) (hab : a < b) :
    (∫⁻ w, loop h j k w * ENNReal.ofReal (legEnergy v L h m (w b) (w a)) ∂law o s j k) ≤
      zed (path o s h) (k*r) * ENNReal.ofReal (1/T * tariff s T v a b) := by
  refine (along hv f.step m (loop_meas h j k) (measurable_pi_apply b)
    (measurable_pi_apply a)).trans ?_
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_right
    (f.pair hv hL hc hT he ht hn a b hab i) (ENNReal.ofReal h)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc ((j+1:ℕ):ℝ≥0∞),← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    show ((j+1:ℕ):ℝ)*h = 1/T by rw [he,Nat.cast_mul,Nat.cast_ofNat,ht],ENNReal.ofReal_mul (by positivity),mul_left_comm]

lemma Fit.self_pair (hv : IsRepulsive v) (hL : 0 < L) (hc : ball o (radius s) ⊆ cell L)
    (hT : 0 < T) (he : j+1 = 2*r) (ht : 2*(r:ℝ)*h = 1/T) (m : ℕ)
    (hn : 4*p ≤ k*r) (a b : Fin k) (hab : a ≠ b) :
    (∫⁻ w, loop h j k w * ENNReal.ofReal (legEnergy v L h m (w a) (w b)) ∂law o s j k) ≤
      zed (path o s h) (k*r) * ENNReal.ofReal (1/T * tariff s T v a b) := by
  rcases lt_or_gt_of_ne hab with ha|hb
  · simp_rw [show ∀ w : Fin k → Fin (j+1) → Space,
        legEnergy v L h m (w a) (w b) = legEnergy v L h m (w b) (w a) from
      fun w => legEnergy_comm _ _ _ _ _ _]
    exact f.ordered hv hL hc hT he ht m hn a b ha
  rw [tariff_comm s T v a b]
  exact f.ordered hv hL hc hT he ht m hn b a hb

end Bulk.Brook
