module

public import Bulk.SmithParcel

/-! # Summing exactly once over the two selected sets -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Smith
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
open Hearth Gauge
variable {V₁ V₂ : Finset Space} {ξ : ℝ}


lemma sum_G (v : Space → ℝ≥0∞) (L : ℝ) (hh : 0 < h) (r s H b D ε : ℝ)
    (l k : ℕ) (W I : Finset (Fin n)) (π : Perm (Fin n)) (P : Paths n j) :
    (∑ G, sliceMass v L h r s H b D ε l k W I G π P) =
      Side.parcel v L h r s H b D l k W I π P := by
  by_cases hi : Peak L h r s H b D k W π P I
  · obtain ⟨G,hg,hu⟩ := both L hh r s H b D ε k W π P hi
    rw [sum_eq_single_of_mem G (mem_univ _) (f:=fun G => sliceMass v L h r s H b D ε l k W I G π P)
      (fun J _ hj => ite_eq_right (fun he => hj (hu J he)))]
    exact (ite_eq_left hg).trans (ite_eq_left hi).symm
  have h₀ (G) : ¬ Both L h r s H b D ε k W I π P G := fun he => hi he.1
  simp only [sliceMass,Side.parcel,ite_eq_right (h₀ _),ite_eq_right hi,sum_const_zero]

lemma partition (hv : Measurable v) (L : ℝ) (hh : 0 < h) (r s H b D ε : ℝ)
    (l k : ℕ) (W : Finset (Fin n)) {F : Perm (Fin n) → Paths n j → ℝ≥0∞}
    (hf : ∀ π, Measurable (F π)) :
    (∑ I, ∑ G, sumAll L (fun π P => F π P * sliceMass v L h r s H b D ε l k W I G π P)) =
      ∫⁻ P, ∑ π, F π P * Harbor.full v L h l π P ∂Law L n j := by
  rw [← Side.partition hv L hh r s H b D l k W hf]
  refine sum_congr rfl fun I _ => ?_
  unfold sumAll
  rw [sum_comm]
  refine sum_congr rfl fun π _ => ?_
  have hg (G : Finset (Fin n)) : Measurable (fun P => F π P * sliceMass v L h r s H b D ε l k W I G π P) :=
    (hf π).mul (sliceMass_meas hv ..)
  rw [← lintegral_finsetSum _ (fun G _ => hg G)]
  refine lintegral_congr fun P => ?_
  rw [← mul_sum,sum_G v L hh]

end Bulk.Smith
