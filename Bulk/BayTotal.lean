module

public import Bulk.BayTorus

/-! # A minimum average gain on any sufficiently large set of labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}
variable {R : ℝ} {I : Finset (Fin j)} {G H : Tests j} {U : Fin j → Space → ℝ}
open Half
variable {P Q : Vec Space n} {S : Finset (Fin n)}
open RareArms Chessboard

def Gain (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (S : Finset (Fin (n+1))) (a : ℝ) :=
  ∀ P Q, ENNReal.ofReal (1+a) * (S.card * (Half.heat hv hL ht (n+1)).1 P Q) ≤
    ∑ i ∈ S, (release hv hL ht i).1 P Q

theorem torus_gain (hv : IsRepulsive v) (hc : Cover v A) (hi : 0 < strength v)
    (hr : ∀ x, R < ‖x‖ → v x = 0) (hL : 0 < L) (ht : 1 ≤ t)
    (hk : 0 < k) (hs : L / k ≤ √t)
    (S : Finset (Fin (n+1))) (hS : 2*k^3 ≤ S.card) :
    Gain hv hL (zero_lt_one.trans_le ht) S (rate v A R / √t) := by
  intro P Q
  simp_rw [heat_sum,release_sum]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
    ← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun u => plane_gain hv hc hi hr hL ht hk hs P _ S hS

lemma release_join (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (i : Fin (n+1)) :
    release hv hL ht i * release hv hL ht i =
      release hv hL (show 0 < 2*t by positivity) i := by
  rw [release,relabel_mul,wide_join hv hL ht one_pos]
  rfl

end Bulk.Bay
