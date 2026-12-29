module

public import Bulk.ReefLimit

/-! # Permutation covariance of a partially decoupled kernel -/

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

lemma sliced_rel (v : Space → ℝ≥0∞) (L h : ℝ) (m j : ℕ) (S : Finset (Fin n))
    (P Q : Vec Space n) (σ : Perm (Fin n)) :
    sliced v L h m j S (P ∘ σ) (Q ∘ σ) = sliced v L h m j (S.image σ) P Q := by
  unfold sliced
  rw [volume_pi,← BoseGas2D.Gas.lintegral_comp_relabel σ]
  refine lintegral_congr fun Z => ?_
  let W := consPath P Z
  change path v L h m S (Q ∘ σ) (W ∘ σ) = path v L h m (S.image σ) Q W
  have he (r) : retained v L m S (fun i => (W ∘ σ) i r) =
      retained v L m (S.image σ) (fun i => W i r) := (retained_rel v L m S (atTime W r) σ).symm
  simp only [path,pathWeight,he]
  congr 1
  exact Equiv.prod_comp σ (fun i => legKernel (Bulk.heat h) (W i) (fun _ => Q i))

lemma lift_rel (hv : IsRepulsive v) (L : ℝ) (ht : 0 < t) (m : ℕ) (S : Finset (Fin n))
    (P Q : Vec Space n) (σ : Perm (Fin n)) :
    liftedMask v L t m S (P ∘ σ) (Q ∘ σ) = liftedMask v L t m (S.image σ) P Q :=
  tendsto_nhds_unique (slice_limit hv L ht m S (P ∘ σ) (Q ∘ σ))
    ((slice_limit hv L ht m (S.image σ) P Q).congr' (.of_forall fun j =>
      (sliced_rel v L (t/(j+1)) m j S P Q σ).symm))

lemma lift_empty (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (P Q : Vec Space n) :
    liftedMask v L t (cutoff hv hL) ∅ P Q = lifted v L t P Q := by
  have he : retained (n:=n) v L (cutoff hv hL) ∅ = energy v L (cutoff hv hL) :=
    funext (retained_empty _ _ _)
  rw [liftedMask,he,lifted,plane_eq hv hL ht]

end Bulk.Reef
