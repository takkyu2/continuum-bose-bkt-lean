module

public import Bulk.PortalRow

/-! # Summing the marked starts commutes with the open endpoint integral -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Portal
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
open Side
variable {A₁ : G → Space}


def joint (v : Space → ℝ≥0∞) (L h r s H b D : ℝ) (l k : ℕ) (W G : Finset (Fin n))
    (π : Perm (Fin n)) (P : Paths n j) :=
  ∫⁻ z, ∑ i ∈ G, part v L h r s H b D l k W G i z π P ∂Half.box L

lemma joint_meas (hv : Measurable v) (L h r s H b D : ℝ) (l k : ℕ)
    (W G : Finset (Fin n)) (π : Perm (Fin n)) :
    Measurable (joint (j:=j) v L h r s H b D l k W G π) :=
  Measurable.lintegral_prod_right' (f:=fun u : Paths n j × Space =>
    ∑ i ∈ G, part v L h r s H b D l k W G i u.2 π u.1)
    (Finset.measurable_sum _ fun _ _ => part_meas hv L h r s H b D l k W G _ π
      measurable_fst measurable_snd)

lemma inner_meas (ha : a+1 = (k+1)*(j+1)) (hv : Measurable v)
    (L h r s H b D : ℝ) (l : ℕ) (W : Finset (Fin n)) (i : Fin n) (π : Perm (Fin n))
    (Z : Paths (spare σ k G).card j) (X : G → Space) :
    Measurable (fun z => Side.inner ha L W G σ Z X
      (part v L h r s H b D l k W G i z) π) := by
  by_cases he : Aligned k W G σ π
  · simp only [Side.inner,dite_eq_left he]
    exact Measurable.lintegral_prod_right' (f:=fun u : Space × (G → Vec Space a) =>
      part v L h r s H b D l k W G i u.1 π (fill ha he Z X u.2))
      (part_meas hv L h r s H b D l k W G _ π ((Side.fill_meas ..).comp measurable_snd) measurable_fst)
  simp [Side.inner,he]

lemma switch (ha : a+1 = (k+1)*(j+1)) (hv : Measurable v)
    (L h r s H b D : ℝ) (l : ℕ) (W : Finset (Fin n)) (π : Perm (Fin n))
    (Z : Paths (spare σ k G).card j) (X : G → Space) :
    (∫⁻ z, ∑ i ∈ G, Side.inner ha L W G σ Z X (part v L h r s H b D l k W G i z) π
      ∂Half.box L) = Side.inner ha L W G σ Z X (joint v L h r s H b D l k W G) π := by
  by_cases he : Aligned k W G σ π
  · let f (z : Space) (M : G → Vec Space a) :=
      ∑ i ∈ G, part v L h r s H b D l k W G i z π (fill ha he Z X M)
    have hf : Measurable (Function.uncurry f) :=
      Finset.measurable_sum _ fun i _ => part_meas hv L h r s H b D l k W G _ π
        ((Side.fill_meas ..).comp measurable_snd) measurable_fst
    simp only [Side.inner,dite_eq_left he]
    refine Eq.trans ?_ (lintegral_lintegral_swap (f:=f) hf.aemeasurable)
    exact lintegral_congr fun z => (lintegral_finsetSum _ fun i _ =>
      part_meas hv L h r s H b D l k W G i π (Side.fill_meas ha he Z X)
        (measurable_const (a:=z))).symm
  simp [Side.inner,he]

end Bulk.Portal
