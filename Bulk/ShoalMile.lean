module

public import Bulk.ShoalDistance

/-! # Integrating a displacement test on a chosen row -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

def mile (I : Finset (Fin j)) (D : ℝ) (o : Space) (i : Fin n) (W : Paths n j) :=
  distance I D o (W i)

lemma mile_meas (I : Finset (Fin j)) (D : ℝ) (o : Space) (i : Fin n) :
    Measurable (mile I D o i) := (distance_meas I D o).comp (measurable_pi_apply i)

lemma zero_mile (hv : IsRepulsive v) (L : ℝ) (hh : 0 < h) (hD : 0 < D) (hi : Interior h I)
    (m : ℕ) (o p q : Space) (P Q : Vec Space n) :
    pathInt (energy v L m) h j (put p P) (put q Q) (mile I D o 0) ≤
    I.card * drift D (duration h j) o p q *
      (walk (duration h j) p q * steps v L h m j P Q) := by
  have hm : Measurable fun Z : Vec (Fin j → Space) (n+1) =>
      pathWeight (energy v L m) h (consPath (put p P) Z) (put q Q) *
        mile I D o 0 (consPath (put p P) Z) :=
    ((measurable_pathWeight (measurable_energy hv.measurable _ _) _ _ _).comp
      (measurable_consPath_right _)).mul ((mile_meas _ _ _ _).comp (measurable_consPath_right _))
  have hu : Measurable fun Z : Vec (Fin j → Space) n =>
      pathWeight (energy v L m) h (consPath P Z) Q :=
    (measurable_pathWeight (measurable_energy hv.measurable _ _) _ _ _).comp (measurable_consPath_right _)
  have he : steps v L h m j P Q = ∫⁻ Z : Vec (Fin j → Space) n,
      pathWeight (energy v L m) h (consPath P Z) Q :=
    Unfold.ofReal_gridKernel (measurable_energy hv.measurable _ _) (energy_nonneg _ _ _) hh _ _ _
  rw [pathInt,outer hm,he,← mul_assoc,← lintegral_const_mul _ hu]
  refine lintegral_mono fun Z => ?_
  simp_rw [cons_put,mile,put_zero]
  rw [mul_comm _ (pathWeight _ _ _ _)]
  exact (without_one hv L hh m p q _ Q (distance_meas _ _ _)).trans
    (mul_le_mul_right (distance_bound hh hD hi o p q) _)

lemma each_mile (hv : IsRepulsive v) (L : ℝ) (hh : 0 < h) (hD : 0 < D) (hi : Interior h I)
    (m : ℕ) (o : Space) (P Q : Vec Space (n+1)) (i : Fin (n+1)) :
    pathInt (energy v L m) h j P Q (mile I D o i) ≤
    I.card * drift D (duration h j) o (P i) (Q i) *
      (walk (duration h j) (P i) (Q i) * steps v L h m j (rest i P) (rest i Q)) := by
  refine le_trans (le_of_eq ?_) (zero_mile hv L hh hD hi m o (P i) (Q i) (rest i P) (rest i Q))
  rw [expose,expose]
  unfold pathInt
  conv_rhs => rw [volume_pi,← BoseGas2D.Gas.lintegral_comp_relabel (swap 0 i)]
  rw [volume_pi]
  refine lintegral_congr fun W => ?_
  change _ = pathWeight (energy v L m) h (consPath P W ∘ swap 0 i) (Q ∘ swap 0 i) *
      mile I D o 0 (consPath P W ∘ swap 0 i)
  rw [path_rel]
  simp only [mile,Function.comp_apply,swap_apply_left]

end Bulk.Shoal
