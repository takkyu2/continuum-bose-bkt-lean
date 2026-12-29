module

public import Bulk.PinnedMean
public import Bulk.PinnedSector

/-! # A tagged cycle and the distinct-pair statistic under the winding constraint -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pinned

open MeasureTheory Set Classical Block Route Survive Turn
open scoped ENNReal Nat
open Bulk.Cubic (Vertex)
open Cut Limit

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}

open BoseGas2D.Gas (orbit)
variable {v : Space → ℝ≥0∞} {L d : ℝ} {E : Event}

lemma by_pair (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (E : Event) :
    value E v L T (n := n+1) (fun π => (∑ i, (((orbit π i).card-1:ℕ):ℝ)) / (((n+1:ℕ):ℝ)*n)) =
      value E v L T (n := n+1) (fun π => (((orbit π 0).card-1:ℕ):ℝ)) / n := by
  simp_rw [div_eq_inv_mul]
  rw [scale,all E hv hL hT (fun k => ((k-1:ℕ):ℝ)),Nat.cast_add,Nat.cast_one]
  rw [mul_inv, mul_left_comm, ← mul_assoc _ _ (value _ _ _ _ _), ← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul]

lemma tag (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hd : 0 < d)
    (h : prob E v L T (n+1) * (2*d*(n+1)) ≤ value E v L T (n := n+1) longest) :
    d*prob E v L T (n+1) ≤ value E v L T (n := n+1)
      (fun π => if d*(n+1) ≤ ((orbit π 0).card:ℝ) then 1 else 0) := by
  let a := d*(n+1)
  have ht : 0 ≤ a := by unfold a;positivity
  let f (k : ℕ) := (if a ≤ (k:ℝ) then 1 else 0 : ℝ)
  have hh := h.trans (mono E hv hL hT (G := fun π => a + ∑ i, f (orbit π i).card)
    (fun π => tag_det π ht))
  have he : value E v L T (n := n+1) (fun _ => a) = a * prob E v L T (n+1) := by
    simpa only [mul_one,prob] using scale E v L T a (fun _ : Perm (Fin (n+1)) => 1)
  rw [add E v L T (fun _ => a) (fun π => ∑ i, f (orbit π i).card),
    he,all E hv hL hT f] at hh
  change d*prob E v L T (n+1) ≤ value E v L T (n := n+1) (fun π => f (orbit π 0).card)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1)
  unfold a at hh
  linarith only [hh]

lemma cycles (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hd : 0 < d)
    (hn : 0 < n) (hsize : 2 ≤ d*(n+1))
    (h : prob E v L T (n+1) * (2*d*(n+1)) ≤ value E v L T (n := n+1) longest) :
    sectorCycles v L T n E d := by
  have htag := tag hv hL hT hd h
  refine ⟨htag,?_⟩
  change d^2/((2:ℕ):ℝ)*prob E v L T (n+1) ≤ value E v L T (n := n+1)
    (fun π => (∑ i, (((orbit π i).card-1:ℕ):ℝ)) / (((n+1:ℕ):ℝ)*n))
  rw [by_pair hv hL hT,le_div_iff₀ (by positivity)]
  push_cast
  refine le_trans (le_of_eq (show d^2/2*prob E v L T (n+1)*n = d*n/2*(d*prob E v L T (n+1))
    by ring)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left htag (by positivity)) ?_
  rw [← scale]
  refine mono E hv hL hT fun π => ?_
  generalize (orbit π 0).card = k
  by_cases ht : d*(n+1) ≤ (k:ℝ)
  · have hk : 1 ≤ k := by exact_mod_cast (show (1:ℝ) ≤ k by linarith)
    rw [ite_eq_left ht,mul_one,Nat.cast_sub hk,Nat.cast_one]
    linarith
  rw [ite_eq_right ht,mul_zero]
  positivity

end Bulk.Pinned
