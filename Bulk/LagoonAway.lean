module

public import Bulk.LagoonBlur
public import Bulk.LagoonJump

/-! # Charging the open part of paths that leave the ball -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lagoon
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}

def inspected (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (W : Space → ℝ≥0∞) (s : ℝ) (o : Space) (B : ℝ≥0∞) (F : Space → ℝ≥0∞) (n k : ℕ) :=
  ∫⁻ p in cell L, disk L s o p * (W p * chain hv hL ht W B F n k p p)

lemma drive_away (ht : 0 < t) (hs : 0 < s) (hk : 0 < k) (hr : 16*√(k*t) ≤ ε*s)
    (hi : Inside L s o p) (F : Space → ℝ≥0∞) :
    drive L t (fun y => outside L s o y * F y) k p ≤
      ENNReal.ofReal ε * ∫⁻ y in cell L, hop L (2*(k*t)) p y * F y := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  cases k with
  | zero => omega
  | succ k =>
    rw [drive]
    refine lintegral_mono fun y => ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_left (jump_loss (by positivity) hs hr hi y) _

lemma cost_away (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (hu : 1 ≤ U) (hw : ∀ x, W x ≤ U) (hs : 0 < s) (o : Space) (hk : 0 < k)
    (hr : 16*√(k*t) ≤ ε*s) (ho : AtMost v L t s W n K) (hU : U ≠ ∞) :
    inspected hv hL ht W s o 0 (outside L s o) (n+k) k ≤
      U^(k+1) * ENNReal.ofReal ε * (2*K) := by
  have he := blur hv hL ht hW ho o (D:=2*(k*t)) (by positivity)
  refine le_trans ?_ (mul_le_mul_right he _)
  rw [← lintegral_const_mul' _ _ (by finiteness : U^(k+1)*ENNReal.ofReal ε ≠ ∞)]
  refine lintegral_mono fun p => ?_
  by_cases hi : Inside L s o p
  · have hq : outside L s o p = 0 := by
      rw [outside,if_pos]; unfold Inside at hi ⊢;linarith
    have hh := peel hv hL ht hW (outer_meas L s o) hu hw 0 n k p p (K:=∞)
      (fun _ _ _ => le_top)
    rw [envelope,hq,zero_add,zero_mul,zero_mul,zero_add] at hh
    rw [disk,if_pos hi,one_mul,one_mul,pow_succ',mul_assoc,mul_assoc]
    exact mul_le_mul' (hw p) (hh.trans (mul_le_mul_right (drive_away ht hs hk hr hi _) _))
  simp [disk,hi]

end Bulk.Lagoon
