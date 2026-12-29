module

public import Bulk.DepotJoint

/-! # Pairs in the same string and pairs in distinct strings -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Depot
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
open Estuary Yard Basin
open Cove (Vec)
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim)
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_pi_pi)


variable [Fintype ι] [DecidableEq ι]

lemma inner_sum (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (P : ι → Paths n j)
    (i w : ι) :
    (∑ t, ∑ u, if (i,t) = (w,u) then (0:ℝ) else legEnergy v L h l (P i t) (P w u)) =
      (if i = w then ∑ t, ∑ u, if t = u then (0:ℝ) else legEnergy v L h l (P i t) (P i u)
        else 0) + (if i = w then 0 else cross v L h l (P i) (P w)) := by
  by_cases hi : i = w
  · subst w; simp
  simp [hi,Inward.cross]

lemma pairs (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (P : ι → Paths n j) :
    pairSum (legEnergy v L h l) (fun u : ι × Fin n => P u.1 u.2) =
      (∑ i, pairSum (legEnergy v L h l) (P i)) + pairSum (cross v L h l) P := by
  simp only [pairSum,Fintype.sum_prod_type]
  have hh (i : ι) :
      (∑ t, ∑ w, ∑ u, if (i,t) = (w,u) then (0:ℝ) else legEnergy v L h l (P i t) (P w u)) =
      (∑ t, ∑ u, if t = u then (0:ℝ) else legEnergy v L h l (P i t) (P i u)) +
        ∑ w, if i = w then 0 else cross v L h l (P i) (P w) := by
    rw [sum_comm]
    simp_rw [inner_sum]
    rw [sum_add_distrib]
    simp
  simp_rw [hh]
  rw [sum_add_distrib,mul_add,Finset.mul_sum]

end Bulk.Depot
