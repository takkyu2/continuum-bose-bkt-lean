module

public import Bulk.ReefTotal
public import Bulk.ReefClose

/-! # Upper bound for the integrated diagonal and normalization by volume -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S U : Finset (Fin n)} {i l : Fin n}
open Surf
variable {p q : Space} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}

lemma strip_diag (v : Space → ℝ≥0∞) (L T : ℝ) (n k : ℕ) (p : Space) :
    strip v L T n k p p = strip v L T n k 0 0 := by simp [strip,hop]

lemma trace_bound (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n k : ℕ) :
    (∫⁻ p in cell L, source hv hL (one_div_pos.mpr hT) (n+k) k p p) ≤
      ENNReal.ofReal (L^3) * (2 * strip v L T n k 0 0 + Z v L T (n+1) *
        ENNReal.ofReal ((n+1:ℝ)/L^3)) := by
  refine (lintegral_mono (μ:=box L) fun p => peel_one hv hL hT n k p p).trans_eq ?_
  simp_rw [strip_diag v L T n k]
  rw [lintegral_const,Half.box,Measure.restrict_apply_univ,Unfold.volume_cell hL,mul_comm]

lemma volume_cancel (hL : 0 < L) (n : ℕ) {A B C : ℝ≥0∞}
    (h : A * (((n+1:ℕ):ℝ≥0∞)*B) ≤ ENNReal.ofReal (L^3) * C) :
    A * (B * ENNReal.ofReal (((n+1:ℕ):ℝ)/L^3)) ≤ C := by
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr
    (show 0 < L^3 by positivity)).ne' ENNReal.ofReal_ne_top).mp
  refine le_trans (le_of_eq ?_) h
  rw [mul_left_comm,mul_left_comm (ENNReal.ofReal _) B,← ENNReal.ofReal_mul (by positivity),
    mul_div_cancel₀ _ (by positivity),ENNReal.ofReal_natCast,mul_comm B]

end Bulk.Reef
