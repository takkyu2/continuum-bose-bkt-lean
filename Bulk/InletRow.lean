module

public import Bulk.InletArm

/-! # Freeing only the observed row when its starting point is outside -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inlet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Estuary
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}
open Cut ContactBound

lemma marked_leg (hh : 0 < h) (v : Space → ℝ≥0∞) (L h' : ℝ) (m : ℕ)
    (x y o : Space) (l : Fin (j+1)) (Y : Paths n j) (Q : Vec Space n) :
    (∫⁻ Z : Fin j → Space,
      pathWeight (energy v L m) h (put (put x Z) Y) (put y Q) *
        see L h' o l (put (put x Z) Y 0)) ≤
      pathWeight (energy v L m) h Y Q * armIntegral h x y (see L h' o l) := by
  have hm := see_meas L h' o l
  rw [ContactBound.arm_eq h x y hm,← lintegral_const_mul]
  · refine lintegral_mono fun Z => ?_
    rw [put_zero,keep_split,mul_assoc]
    exact mul_le_mul_right (mul_le_mul_left
      (mul_le_of_le_one_right' (keep_le hh _ _ _ _ _)) _) _
  exact (Unfold.measurable_legKernel_heat h (measurable_consPoint x _) measurable_const).mul
    (hm.comp (measurable_consPoint x _))

lemma mark_out (hv : IsRepulsive v) (hh : 0 < h) (hε : 0 < ε) (hw : Wide R (duration h j) ε)
    (hR : 0 < R) (he : ¬Inside L (4*R) o x) (m : ℕ) (l : Fin (j+1)) (y : Space)
    (P Q : Vec Space n) :
    pathInt (energy v L m) h j (put x P) (put y Q) (fun w => see L R o l (w 0)) ≤
      ENNReal.ofReal ε * mix L R o x *
        (walk (2*duration h j) x y * steps v L h m j P Q) := by
  have hm : Measurable fun Z : Vec (Fin j → Space) (n+1) =>
      pathWeight (energy v L m) h (consPath (put x P) Z) (put y Q) *
        see L R o l (consPath (put x P) Z 0) :=
    ((measurable_pathWeight (measurable_energy hv.measurable _ _) _ _ _).comp
      (measurable_consPath_right _)).mul
        ((see_meas _ _ _ _).comp ((measurable_pi_apply _).comp (measurable_consPath_right _)))
  have hu : Measurable fun Z : Vec (Fin j → Space) n =>
      pathWeight (energy v L m) h (consPath P Z) Q :=
    (measurable_pathWeight (measurable_energy hv.measurable _ _) _ _ _).comp (measurable_consPath_right _)
  have hq : steps v L h m j P Q = ∫⁻ Z : Vec (Fin j → Space) n,
      pathWeight (energy v L m) h (consPath P Z) Q :=
    Unfold.ofReal_gridKernel (measurable_energy hv.measurable _ _) (energy_nonneg _ _ _) hh _ _ _
  rw [pathInt,outer hm,hq,← mul_assoc,← lintegral_const_mul _ hu]
  refine lintegral_mono fun Z => ?_
  simp_rw [cons_put]
  refine (marked_leg hh _ _ _ _ _ _ _ _ _ _).trans ?_
  rw [mul_comm (pathWeight _ _ _ _)]
  exact mul_le_mul_left (arm_loss hh hε hw hR he l y) _

end Bulk.Inlet
