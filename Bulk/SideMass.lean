module

public import Bulk.SideSpec

/-! # Conditional mass for each matching of the fixed exterior -/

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


lemma exact_row (F : Fit ha v C R L h r s A H) (e : Aligned k W G σ π) (l : ℕ)
    (hr : Ready L h r s H b D k W G σ Z A₁) :
    let Y := Depot.head σ k G Z A₁
    (∫⁻ M, parcel v L h r s H b D l k W G π (fill ha e Z A₁ M)
      ∂Measure.pi fun _ => volumeRow L a) =
      outer v L h l σ k G Z A₁ * Lane.mass ha v L h r s H l Z G Y (endAt σ k Y) σ π := by
  intro Y
  by_cases he : Legal L h r s H k Z G Y (endAt σ k Y) σ π
  · rw [Lane.mass,ite_eq_left he,head_first,← Depot.integrate F,
      ← lintegral_const_mul _ (weight_meas F ..)]
    refine lintegral_congr fun M => ?_
    simp only [parcel,criterion ha e F.step hr M]
    by_cases hi : ∀ i, Inside L r (A₁ i) (group ha A₁ M i)
    · rw [ite_eq_left (And.intro he hi)]
      exact Depot.full ha e Z A₁ M _ _ _ _ hi
    rw [ite_eq_right (fun hu => hi hu.2),weight_zero hi,mul_zero]
  rw [Lane.mass,ite_eq_right he,mul_zero]
  have h₁ (M : G → Vec Space a) : ¬ Peak L h r s H b D k W π (fill ha e Z A₁ M) G :=
    fun hp => he (((criterion ha e F.step hr M).mp hp).1)
  simp only [parcel,ite_eq_right (h₁ _),lintegral_zero]

lemma empty (ha : a+1 = (k+1)*(j+1)) (e : Aligned k W G σ π) (v : Space → ℝ≥0∞)
    (l : ℕ) (hr : ¬Ready L h r s H b D k W G σ Z A₁) (M : G → Vec Space a) :
    parcel v L h r s H b D l k W G π (fill ha e Z A₁ M) = 0 :=
  ite_eq_right (fun hp => hr ⟨π,_,view ha e Z A₁ M,hp⟩)

end Bulk.Side
