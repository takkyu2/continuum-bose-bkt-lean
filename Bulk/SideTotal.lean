module

public import Bulk.SideInner

/-! # Removing the reference permutation from the conditional mass -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Side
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
open Depot
variable {A₁ : G → Space} {O : Point → Space}


lemma mass_eq (F : Fit ha v C R L h r s A H) (l : ℕ)
    (hr : Ready L h r s H b D k W G σ Z A₁) (π : Perm (Fin n)) :
    let Y := Depot.head σ k G Z A₁
    inner ha L W G σ Z A₁ (parcel v L h r s H b D l k W G) π =
      outer v L h l σ k G Z A₁ * Lane.mass ha v L h r s H l Z G Y (endAt σ k Y) σ π := by
  by_cases he : Aligned k W G σ π
  · rw [inner,dite_eq_left he]
    exact exact_row F he l hr
  obtain ⟨τ,P,ht,_⟩ := hr
  have hn : ¬Agree G σ π := fun hg => he ⟨ht.sub,hg⟩
  simp [inner,he,Lane.mass,Lane.Legal,hn]

lemma zero_eq (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (l : ℕ)
    (hr : ¬Ready L h r s H b D k W G σ Z A₁) (π : Perm (Fin n)) :
    inner ha L W G σ Z A₁ (parcel v L h r s H b D l k W G) π = 0 := by
  unfold inner
  split
  · rename_i he
    simp only [empty ha he v l hr,lintegral_zero]
  rfl

end Bulk.Side
