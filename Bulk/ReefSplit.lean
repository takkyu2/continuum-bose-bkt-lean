module

public import Bulk.ReefLimit
public import Bulk.UnfoldChain

/-! # A free row factors from a kernel with any number of released labels -/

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

lemma path_split (v : Space → ℝ≥0∞) (L h : ℝ) (m : ℕ) (hD : 0 ∈ D)
    (W : Paths (n+1) j) (Q : Vec Space (n+1)) :
    path v L h m D Q W = legKernel (Bulk.heat h) (W 0) (fun _ => Q 0) *
      path v L h m (lower D) (drop Q) (drop W) := by
  simp only [path,pathWeight,Fin.prod_univ_succ,mul_assoc,retained_zero v L m hD]
  rfl

lemma sliced_split (hv : IsRepulsive v) (L : ℝ) (hh : 0 < h) (m j : ℕ) (hD : 0 ∈ D)
    (P Q : Vec Space (n+1)) :
    sliced v L h m j D P Q = walk (duration h j) (P 0) (Q 0) *
      sliced v L h m j (lower D) (drop P) (drop Q) := by
  let f := fun X : Fin j → Space =>
    legKernel (Bulk.heat h) (Fin.cons (P 0) X : Fin (j+1) → Space) (fun _ => Q 0)
  have hf : Measurable f := by unfold f;fun_prop
  let g := fun Z : Vec (Fin j → Space) n =>
    path v L h m (lower D) (drop Q) (consPath (drop P) Z)
  have hg : Measurable g := path_meas hv L h m j (lower D) (drop P) (drop Q)
  have he : (∫⁻ X, f X) = walk (duration h j) (P 0) (Q 0) :=
    Unfold.lintegral_free_leg hh (Q 0) j (P 0)
  simp only [sliced,path_split v L h m hD]
  change (∫⁻ Z : Vec (Fin j → Space) (n+1), f (Z 0)*g (drop Z)) =
    walk (duration h j) (P 0) (Q 0) * ∫⁻ Z, g Z
  rw [← he,volume_pi,int_split volume hf hg,← volume_pi]

lemma lift_split (hv : IsRepulsive v) (L : ℝ) (ht : 0 < t) (m : ℕ) (hD : 0 ∈ D)
    (P Q : Vec Space (n+1)) :
    liftedMask v L t m D P Q = walk t (P 0) (Q 0) *
      liftedMask v L t m (lower D) (drop P) (drop Q) := by
  refine tendsto_nhds_unique (slice_limit hv L ht m D P Q)
    ((ENNReal.Tendsto.const_mul (slice_limit hv L ht m (lower D) (drop P) (drop Q))
      (Or.inr (walk_fin t (P 0) (Q 0)))).congr' ?_)
  filter_upwards with j
  rw [sliced_split hv L (by positivity) _ _ hD,duration,mul_div_cancel₀ _ (by positivity)]

end Bulk.Reef
