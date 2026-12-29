module

public import Bulk.SideMass

/-! # Comparing the integrated payment before averaging the exterior -/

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


def inner (ha : a+1 = (k+1)*(j+1)) (L : ℝ) (W G : Finset (Fin n))
    (σ : Perm (Fin n)) (Z : Paths (spare σ k G).card j) (X : G → Space)
    (F : Perm (Fin n) → Paths n j → ℝ≥0∞) (π : Perm (Fin n)) :=
  if he : Aligned k W G σ π then
    ∫⁻ M, F π (fill ha he Z X M) ∂Measure.pi fun _ => volumeRow L a else 0

lemma fill_meas (ha : a+1 = (k+1)*(j+1)) (e : Aligned k W G σ π)
    (Z : Paths (spare σ k G).card j) (X : G → Space) :
    Measurable (fill ha e Z X) := by
  have hs : Measurable (lay e Z) := by
    refine measurable_pi_iff.mpr fun i => ?_
    unfold lay
    simp only [Function.comp_apply]
    cases (line e).symm i <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  exact hs.comp (group_meas ha X)

lemma lower (F : Fit ha v C R L h r s A H) (l : ℕ)
    (Z : Paths (spare σ k G).card j) (X : G → Space)
    (ht : u ≤ s*√(((k+1:ℕ):ℝ)*duration h j)) (hr : u ≤ r) (hu : u ≤ B)
    (hK : K ≤ 1) (O : Point → Space) (c g p f : ℕ) (ε b D : ℝ) (W : Finset (Fin n))
    (π : Perm (Fin n)) :
    let Y := Depot.head σ k G Z X
    let M := parcel (j:=j) v L h r s H b D l k W G
    loaded W g p f ε π K (short c (pool L B O G Y (endAt σ k Y) π)) *
      inner ha L W G σ Z X M π ≤
    inner ha L W G σ Z X (fun τ P => payment L h B r u H b D c k g p f ε K W O τ P * M τ P) π := by
  intro Y M
  by_cases he : Aligned k W G σ π
  · simp only [inner,dite_eq_left he]
    have hm : Measurable (fun N => M π (fill ha he Z X N)) :=
      (parcel_meas F.meas ..).comp (fill_meas ..)
    rw [← lintegral_const_mul _ hm]
    refine lintegral_mono fun N => ?_
    by_cases hp : Peak L h r s H b D k W π (fill ha he Z X N) G
    · exact mul_le_mul_left ((view ha he Z X N).pay hp F.step ht hr hu hK O c g p f ε) _
    simp only [M,parcel,ite_eq_right hp,mul_zero,le_refl]
  simp [inner,he]

end Bulk.Side
