module

public import Bulk.GaugeCost

/-! # Monotone comparison of a pathwise mask with its integrated version -/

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


def pay (obs : Bulk.Test p) (L : ℝ) (π : Perm (Fin n)) (P : Paths n j) :=
  ENNReal.ofReal (obs.pay (phase L obs.z π P))

lemma pay_meas (obs : Bulk.Test p) (L : ℝ) (π : Perm (Fin n)) :
    Measurable (pay (j:=j) obs L π) :=
  (obs.meas.comp (measurable_phase ..)).ennreal_ofReal

lemma lower (F : Fit ha v C R L h r s A H) (l : ℕ)
    (Z : Paths (spare σ k G).card j) (X : G → Space)
    (ht : u ≤ s*√(((k+1:ℕ):ℝ)*duration h j)) (hr : u ≤ r) (hu : u ≤ B)
    (hp : 0 ≤ η) (P₀ b D : ℝ) (c g : ℕ) [NeZero g] (W : Finset (Fin n))
    (obs : Bulk.Test p) (π : Perm (Fin n)) :
    let Y := Depot.head σ k G Z X
    let M := parcel (j:=j) v L h r s H b D l k W G
    let J := test (j:=j) g obs η L h B r u H b D P₀ c k W
    inner ha L W G σ Z X (fun τ P => J τ P * M τ P) π ≤
      debit g obs η (Lane.short c (pool L B (Avenue.center P₀) G Y (endAt σ k Y) π)) *
        inner ha L W G σ Z X M π := by
  intro Y M J
  by_cases he : Aligned k W G σ π
  · simp only [Side.inner,dite_eq_left he]
    have hm : Measurable (fun N => M π (fill ha he Z X N)) :=
      (parcel_meas F.meas ..).comp (fill_meas ..)
    rw [← lintegral_const_mul _ hm]
    refine lintegral_mono fun N => ?_
    by_cases h₀ : Peak L h r s H b D k W π (fill ha he Z X N) G
    · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Meter.more hp ?_ obs.pos)) _
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,
        (view ha he Z X N).poor h₀ F.step ht hr hu (mem_filter.mp hi).2⟩
    simp only [M,parcel,ite_eq_right h₀,mul_zero,le_refl]
  simp [Side.inner,he]

end Bulk.Gauge
