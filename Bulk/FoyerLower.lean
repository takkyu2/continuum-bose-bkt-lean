module

public import Bulk.GaugeLower
public import Bulk.PortalOnce

/-! # The score for pairs of lattice points is measurable and monotone -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Foyer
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
open Atrium
variable {κ₀ : ℝ}


def test (g : ℕ) [NeZero g] (p : ℕ) (η κ₀ L h B r u H b D P₀ : ℝ)
    (c k : ℕ) (W : Finset (Fin n)) (π : Perm (Fin n)) (Q : Paths n j) :=
  score g p η κ₀ (Dial.erase g (poor L h B r u H b D c k W (Avenue.center P₀) π Q))

lemma test_meas (g : ℕ) [NeZero g] (p : ℕ) (η κ₀ L h B r u H b D P₀ : ℝ)
    (c k : ℕ) (W : Finset (Fin n)) (π : Perm (Fin n)) :
    Measurable (test (j:=j) g p η κ₀ L h B r u H b D P₀ c k W π) := by
  let J := poor (j:=j) L h B r u H b D c k W (Avenue.center P₀) π
  change Measurable (fun Q => score g p η κ₀ (Dial.erase g (J Q)))
  simp_rw [← Gauge.finite_sum g _ (score g p η κ₀)]
  exact Finset.measurable_fun_sum _ fun F _ =>
    measurable_const.mul (Gauge.flag_meas J (fun _ => poor_meas ..) F)

lemma lower (F : Fit ha v C R L h r s A H) (l : ℕ)
    (Z : Paths (spare σ k G).card j) (X : G → Space)
    (ht : u ≤ s*√(((k+1:ℕ):ℝ)*duration h j)) (hr : u ≤ r) (hu : u ≤ B)
    (hp : 0 ≤ η) (P₀ b D : ℝ) (c g : ℕ) [NeZero g] (W : Finset (Fin n))
    (p : ℕ) (κ₀ : ℝ) (π : Perm (Fin n)) :
    let Y := Depot.head σ k G Z X
    let M := parcel (j:=j) v L h r s H b D l k W G
    let J := test (j:=j) g p η κ₀ L h B r u H b D P₀ c k W
    inner ha L W G σ Z X (fun τ P => J τ P * M τ P) π ≤
      score g p η κ₀ (Dial.erase g (Lane.short c (pool L B (Avenue.center P₀) G Y (endAt σ k Y) π))) *
        inner ha L W G σ Z X M π := by
  intro Y M J
  by_cases he : Aligned k W G σ π
  · simp only [Side.inner,dite_eq_left he]
    have hm : Measurable (fun N => M π (fill ha he Z X N)) :=
      (parcel_meas F.meas ..).comp (fill_meas ..)
    rw [← lintegral_const_mul _ hm]
    refine lintegral_mono fun N => ?_
    by_cases h₀ : Peak L h r s H b D k W π (fill ha he Z X N) G
    · refine mul_le_mul_left (score_mono hp ?_) _
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,
        (view ha he Z X N).poor h₀ F.step ht hr hu (mem_filter.mp hi).2⟩
    simp only [M,parcel,ite_eq_right h₀,mul_zero,le_refl]
  simp [Side.inner,he]

end Bulk.Foyer
