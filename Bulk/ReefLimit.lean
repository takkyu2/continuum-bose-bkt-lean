module

public import Bulk.ReefGrid

/-! # The ordered continuum kernel with a fixed set of free labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S U : Finset (Fin n)} {i l : Fin n}
open Cut
variable {D : Finset (Fin (n+1))}

def liftedMask (v : Space → ℝ≥0∞) (L t : ℝ) (m : ℕ) (S : Finset (Fin n))
    (P Q : Vec Space n) := ENNReal.ofReal (boundedKernel (retained v L m S) t P Q)

lemma slice_limit (hv : IsRepulsive v) (L : ℝ) (ht : 0 < t) (m : ℕ) (S : Finset (Fin n))
    (P Q : Vec Space n) :
    Tendsto (fun j : ℕ => sliced v L (t/(j+1)) m j S P Q) atTop (𝓝 (liftedMask v L t m S P Q)) := by
  obtain ⟨B,hB⟩ := retained_bound v L m n
  refine ((ENNReal.continuous_ofReal.tendsto _).comp
    (Bulk.tendsto_gridKernel (retained_meas hv L m S) (hB S) ht P Q)).congr' ?_
  exact Eventually.of_forall fun j => Unfold.ofReal_gridKernel (retained_meas hv L m S)
    (retained_nonneg _ _ _ _) (show 0 < t/((j:ℝ)+1) by positivity) Q j P

lemma lift_mono (hv : IsRepulsive v) (L : ℝ) (ht : 0 < t) (m : ℕ)
    (P Q : Vec Space n) (hSU : S ⊆ U) :
    liftedMask v L t m S P Q ≤ liftedMask v L t m U P Q :=
  le_of_tendsto_of_tendsto' (slice_limit hv L ht m S P Q) (slice_limit hv L ht m U P Q)
    (fun j => sliced_mono v L (by positivity) m j P Q hSU)

lemma lift_count (hv : IsRepulsive v) (L : ℝ) (ht : 0 < t) (m : ℕ)
    (P Q : Vec Space (n+1)) (D : Finset (Fin (n+1))) :
    (∑ i ∈ D, liftedMask v L t m {i} P Q) + 2*liftedMask v L t m ∅ P Q ≤
      D.card * liftedMask v L t m ∅ P Q + 2*liftedMask v L t m D P Q := by
  have hs := fun S => slice_limit hv L ht m S P Q
  have hc (S : Finset (Fin (n+1))) {a : ℝ≥0∞} (ha : a ≠ ∞) :=
    ENNReal.Tendsto.const_mul (hs S) (Or.inr ha)
  exact le_of_tendsto_of_tendsto'
    ((tendsto_finsetSum D (fun i _ => hs {i})).add (hc ∅ (a:=2) (by norm_num)))
    ((hc ∅ (ENNReal.natCast_ne_top _)).add (hc D (a:=2) (by norm_num)))
    (fun j => sliced_count hv L (by positivity) m j P Q D)

end Bulk.Reef
