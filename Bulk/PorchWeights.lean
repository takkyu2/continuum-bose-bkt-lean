module

public import Bulk.PorchRotate

/-! # Time rotation preserves the interaction and all the free links -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Porch
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Filter Topology Current Shoal Inward Cabin
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T} {O : Fin m → Space} {Y : Paths n j}
    {S : Finset ι} {X : ι → Space}
open BoseGas2D.Gas (pairSum pairSum_comp links lintegral_comp_relabel)
open BoseGas2D.Gas.LoopBounds (lintegral_pi_pi blockKernel blockNext)
open Harbor


lemma weights (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (π : Perm (Fin n)) (Y : Paths n j) :
    Harbor.full v L h l π (rotate π Y) = Harbor.full v L h l π Y := by
  have hp (u : Fin (j+1)) : energy v L l (fun i => rotate π Y i u) =
      energy v L l (fun i => Y i (finRotate _ u)) := by
    let F := fun x y : Space => (min (pairValue v L (x-y)) l).toReal
    change energy v L l (fun i => Y (if u.val+1 < j+1 then i else π i) (finRotate _ u)) = _
    by_cases hu : u.val+1 < j+1
    · simp only [ite_eq_left hu]
    simp only [ite_eq_right hu]
    exact pairSum_comp (E:=F) π (fun i => Y i (finRotate _ u))
  have h₁ : pairSum (legEnergy v L h l) (rotate π Y) = pairSum (legEnergy v L h l) Y := by
    rw [pairSum_legEnergy,pairSum_legEnergy]
    simp_rw [hp]
    exact congrArg (h * ·) (Equiv.sum_comp (finRotate (j+1))
      (fun u => energy v L l (fun i => Y i u)))
  let F (z : Fin n × Fin (j+1)) := hop L h (Y z.1 z.2) (rotate π Y z.1 z.2)
  unfold Harbor.full Shore.dens links blockKernel
  rw [h₁]
  congr 1
  simp_rw [← shift]
  rw [← Fintype.prod_prod_type',← Fintype.prod_prod_type']
  exact Equiv.prod_comp (turn π j) F

end Bulk.Porch
