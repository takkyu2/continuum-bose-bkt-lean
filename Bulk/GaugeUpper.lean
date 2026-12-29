module

public import Bulk.GaugeLower

/-! # The phase cost is constant on every admitted inner fiber -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gauge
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
open Dial Side Bulk.Cubic
variable {P₀ : ℝ} {o : Space} {obs : Bulk.Test p}
variable [NeZero g] {p₀ : ℝ}


lemma upper (F : Fit ha v C R L h r s A H) (l : ℕ)
    (Z : Paths (spare σ k G).card j) (X : G → Space) (hr : 4*r < L)
    (b D : ℝ) (W : Finset (Fin n)) (obs : Bulk.Test p) (π : Perm (Fin n)) :
    let Y := Depot.head σ k G Z X
    let M := parcel (j:=j) v L h r s H b D l k W G
    ENNReal.ofReal (obs.pay (exterior L obs.z σ k G Z X +
      selected L obs.z G Y (endAt σ k Y) π)) * inner ha L W G σ Z X M π =
      inner ha L W G σ Z X (fun τ P => pay obs L τ P * M τ P) π := by
  intro Y M
  by_cases he : Aligned k W G σ π
  · simp only [Side.inner,dite_eq_left he]
    have hm : Measurable (fun N => M π (fill ha he Z X N)) :=
      (parcel_meas F.meas ..).comp (fill_meas ..)
    rw [← lintegral_const_mul _ hm]
    refine lintegral_congr fun N => ?_
    by_cases h₀ : Peak L h r s H b D k W π (fill ha he Z X N) G
    · have hs := F.ratio
      rw [Cabin.total ha] at hs
      have hl : 0 < L := lt_of_le_of_lt (by positivity) F.box
      rw [pay,Gauge.split ha he Z X N hl hr obs.z h₀ hs]
    simp only [M,parcel,ite_eq_right h₀,mul_zero]
  simp [Side.inner,he]

end Bulk.Gauge
