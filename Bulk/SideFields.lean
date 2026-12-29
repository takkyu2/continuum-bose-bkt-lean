module

public import Bulk.SideSplit

/-! # Measurable conditional integrals in the exterior and origins -/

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


abbrev Fields (σ : Perm (Fin n)) (k : ℕ) (G : Finset (Fin n)) (j : ℕ) :=
  Paths (spare σ k G).card j × (G → Space)

def measure (σ : Perm (Fin n)) (k : ℕ) (G : Finset (Fin n)) (L : ℝ) (j : ℕ) :
    Measure (Fields σ k G j) :=
  (Law L (spare σ k G).card j).prod (Measure.pi fun _ => box L)

lemma fill_all (ha : a+1 = (k+1)*(j+1)) (e : Aligned k W G σ π) :
    Measurable (fun u : Fields σ k G j × (G → Vec Space a) =>
      fill ha e u.1.1 u.1.2 u.2) := by
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [fill,lay,Function.comp_apply]
  cases (line e).symm i with
  | inl x =>
    simp only [Sum.elim_inl,group,insideRow]
    have hc : Measurable (fun u : Fields σ k G j × (G → Vec Space a) =>
        (Fin.cons (u.1.2 x.1) (u.2 x.1) : Leg a)) :=
      Unfold.measurable_cons (by fun_prop) (by fun_prop)
    exact ((measurable_pi_apply x.2).comp (blocks_meas ha)).comp hc
  | inr z => simp only [Sum.elim_inr];fun_prop

def atField (ha : a+1 = (k+1)*(j+1)) (L : ℝ) (W G : Finset (Fin n))
    (σ : Perm (Fin n)) (F : Perm (Fin n) → Paths n j → ℝ≥0∞)
    (π : Perm (Fin n)) (u : Fields σ k G j) := inner ha L W G σ u.1 u.2 F π

lemma field_meas (ha : a+1 = (k+1)*(j+1)) (L : ℝ) (W G : Finset (Fin n)) (σ : Perm (Fin n))
    {F : Perm (Fin n) → Paths n j → ℝ≥0∞} (hf : Measurable (F π)) :
    Measurable (atField ha L W G σ F π) := by
  unfold atField
  by_cases he : Aligned k W G σ π
  · simp only [inner,dite_eq_left he]
    exact Measurable.lintegral_prod_right' (f:=fun u : Fields σ k G j × (G → Vec Space a) =>
      F π (fill ha he u.1.1 u.1.2 u.2)) (hf.comp (fill_all ha he))
  simp [inner,he,measurable_const]

end Bulk.Side
