module

public import Bulk.DepotShape

/-! # Exact factorization of the interaction energy -/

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
variable {X Y : Fin n → Space} {Z : Paths (spare σ k G).card j}
    {T₀ : G → Paths (k+1) j} {e : Aligned k W G σ π}


lemma formula (e : Aligned k W G σ π) (Z : Paths (spare σ k G).card j)
    (A : G → Paths (k+1) j) (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) :
    pairSum (legEnergy v L h l) (lay e Z A) =
      pairSum (legEnergy v L h l) Z + (∑ i, cost v L h l Z (A i)) +
        pairSum (cross v L h l) A := by
  have he : lay e Z A ∘ line e = Sum.elim (fun u : Front G k => A u.1 u.2) Z := by
    ext1 i
    rw [Function.comp_apply,lay,Function.comp_apply,Equiv.symm_apply_apply]
  rw [← pairSum_comp (E:=legEnergy v L h l) (line e) (lay e Z A),he,
    pairSum_sum_elim (legEnergy_comm v L h l),pairs]
  simp only [Cabin.cost,Cabin.outside,Front,Fintype.sum_prod_type,sum_add_distrib]
  ring

lemma prod_fac (I : Finset ι) (u : ι → ℝ) : ∏ i ∈ I, fac (-u i) = fac (-(∑ i ∈ I, u i)) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I h ih => rw [prod_insert h,sum_insert h,ih,fac_mul,neg_add]

lemma potential (e : Aligned k W G σ π) (Z : Paths (spare σ k G).card j)
    (A : G → Paths (k+1) j) (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) :
    fac (-pairSum (legEnergy v L h l) (lay e Z A)) =
      fac (-pairSum (legEnergy v L h l) Z) * joint v L h l Z A := by
  rw [formula,joint,prod_fac univ (fun i => cost v L h l Z (A i)),fac_mul,fac_mul]
  congr 1
  ring

end Bulk.Depot
