module

public import Bulk.PortalAll
public import Bulk.SideAll

/-! # One charge per marked label at most, independently of the mesh -/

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


def broken (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (π : Perm (Fin n)) (P : Paths n j)
    (i : Fin n) := ∫⁻ z, gap v L h l π P i z ∂Half.box L

lemma broken_meas (hv : Measurable v) (L h : ℝ) (l : ℕ) (π : Perm (Fin n)) (i : Fin n) :
    Measurable (fun P : Paths n j => broken v L h l π P i) :=
  Measurable.lintegral_prod_right' (f:=fun u : Paths n j × Space => gap v L h l π u.1 i u.2)
    (gap_meas hv L h l π i measurable_fst measurable_snd)

lemma once (L h r s H b D : ℝ) (k : ℕ) (W : Finset (Fin n))
    (π : Perm (Fin n)) (P : Paths n j) (f : Fin n → ℝ≥0∞) :
    (∑ G, ∑ i ∈ G, if Largest L h r s H b D k W π P i G then f i else 0) ≤
      ∑ i ∈ W, f i := by
  let a (i : Fin n) (G : Finset (Fin n)) := if Largest L h r s H b D k W π P i G then f i else 0
  have he (G : Finset (Fin n)) : (∑ i ∈ G, a i G) ≤ ∑ i ∈ W, a i G := by
    refine le_trans (le_of_eq (sum_subset (inter_subset_left (s₂:=W)) ?_).symm)
      (sum_le_sum_of_subset inter_subset_right)
    intro i hi hh
    exact ite_eq_right fun hu => hh (mem_inter.mpr ⟨hi,(mem_filter.mp (hu.1.2.1 hi)).1⟩)
  refine le_trans (sum_le_sum (s:=univ) fun G _ => he G) ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  by_cases hs : ∃ G, Largest L h r s H b D k W π P i G
  · obtain ⟨G,hg⟩ := hs
    rw [sum_eq_single_of_mem G (mem_univ _) (fun I _ hi =>
      ite_eq_right (fun ht => hi (unique ht hg)))]
    exact (ite_eq_left hg).le
  push Not at hs
  simp [a,hs]

lemma charges (hv : Measurable v) (L h r s H b D : ℝ) (l k : ℕ) (W : Finset (Fin n))
    (π : Perm (Fin n)) (P : Paths n j) :
    (∑ G, Portal.joint v L h r s H b D l k W G π P) ≤
      ∑ i ∈ W, broken v L h l π P (path π i k) := by
  have hm (G : Finset (Fin n)) (i : Fin n) :
      Measurable (fun z => part v L h r s H b D l k W G i z π P) :=
    part_meas hv L h r s H b D l k W G i π measurable_const measurable_id
  have hu (i : Fin n) : Measurable (fun z => gap v L h l π P (path π i k) z) :=
    gap_meas hv L h l π _ measurable_const measurable_id
  unfold Portal.joint broken
  rw [← lintegral_finsetSum _ (fun G _ => Finset.measurable_sum G fun i _ => hm G i),
    ← lintegral_finsetSum _ (fun i _ => hu i)]
  exact lintegral_mono fun z => once L h r s H b D k W π P fun i => gap v L h l π P (path π i k) z

end Bulk.Portal
