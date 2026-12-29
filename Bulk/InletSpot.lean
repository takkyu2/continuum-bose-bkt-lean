module

public import Bulk.InletStart

/-! # Accounting for the initial ball and the error of a distant mark -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inlet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Estuary
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}
open Cut

def special (W F : Space → ℝ≥0∞) (P : Vec Space (n+1)) := factors W P * F (P 0)

lemma special_meas (hW : Measurable W) {F : Space → ℝ≥0∞} (hf : Measurable F) (n : ℕ) :
    Measurable (special (n:=n) W F) := (factors_meas hW).mul (hf.comp (measurable_pi_apply _))

lemma mark_bound (hv : IsRepulsive v) (hh : 0 < h) (hε : 0 < ε) (hw : Wide R (duration h j) ε)
    (hR : 0 < R) (L : ℝ) (m : ℕ) (o : Space) (l : Fin (j+1)) (P Q : Vec Space (n+1)) :
    pathInt (energy v L m) h j P Q (fun w => see L R o l (w 0)) ≤
      steps v L h m j P Q * disk L (4*R) o (P 0) +
      ENNReal.ofReal ε * mix L R o (P 0) * widen (duration h j) (steps v L h m j) P Q := by
  by_cases he : Inside L (4*R) o (P 0)
  · refine le_add_right (le_trans ?_ (le_of_eq
      (pathInt_const (measurable_energy hv.measurable _ _) (energy_nonneg _ _ _) hh _ _ _ _)))
    refine lintegral_mono fun Z => mul_le_mul_right ?_ _
    change disk L (2*R) o (consPath P Z 0 l) ≤ disk L (4*R) o (P 0)
    simp only [disk,if_pos he];split <;> simp
  refine le_add_left ?_
  have h0 := mark_out hv hh hε hw hR he m l (Q 0) (drop P) (drop Q)
  have ht (X : Vec Space (n+1)) : put (X 0) (drop X) = X := by
    funext i; cases i using Fin.cases <;> simp [drop]
  rw [ht,ht] at h0
  exact h0

lemma mark_stable (L R : ℝ) (o : Space) (l : Fin (j+1)) :
    Stable L (fun Y : Paths (n+1) j => see L R o l (Y 0)) :=
  fun _ _ => disk_per L (2*R) o _ _

end Bulk.Inlet
