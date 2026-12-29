module

public import Bulk.FairwayCosts
public import Bulk.SandflatGlobal
public import Bulk.SurfsideGain

/-! # Matching long labels in a common spatial box -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Marina
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds Half
open Filter Topology Littoral
open Basin (fac fac_mul fac_pos fac_le fac_zero fac_fin fac_shift)
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum orbit measurable_links pairSum_nonneg)
open BoseGas2D.Gas.LoopBounds (blockKernel)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : Space → ℝ≥0∞} {L T β t s h d b x R A H c δ θ C ε α η K I B D M u : ℝ}
    {n m j k r l a p q i N : ℕ} {O : Fin m → Space} {y z o : Space} {U V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hh : 0 < h} {hT : 0 < T}
    {Y : Paths n j} {π : Perm (Fin n)} {g w : Leg j → ℝ} {X : ι → Leg j}


open Inward (duration phase duration_pos phase_nn phase_le)
open Canal (bridge pinned)
open Function (update)
variable {a₀ i₀ b₀ : Fin n} {P Q : Leg j} {F : Paths n j → ℝ≥0∞}

open Inward (Guard potential potential_meas swap)
open Cabin (cap crest crest_pos short_phase reach portion portion_pos)
open Inshore
variable {S S' : Finset ι} {P₀ P₁ P₂ : ι → Space} {x₀ x₁ x₂ : Space}

open Sail (path trail)
open Deck (flag)
open Fairway (returns escapes)
open Surfside (Spaced Frame)
open Breakers (Z)
open Cove (Vec)
open Classical
variable {σ : Perm ι} {w₀ i₀ : ι} {f : ι → κ} {J J' I₀ : Finset (Fin n)}
    {G : Model (Leg j)} {γ ξ χ ζ : ℝ}

def Apart (σ : Perm ι) (k : ℕ) (i w : ι) :=
  k < (orbit σ i).card ∧ k < (orbit σ w).card ∧
  i ≠ w ∧ w ∉ trail σ k i ∧ i ∉ trail σ k w

structure Match (J S U : Finset ι) (τ : ι → ι) (E : ι → ι → Prop) : Prop where
  src : S ⊆ J
  dst : ∀ i ∈ S, τ i ∈ J
  inj : Set.InjOn τ ↑S
  use : ∀ i ∈ S, E i (τ i)
  left : U ⊆ J
  stop : ∀ i ∈ U, ∀ w ∈ U, ¬E i w
  count : J.card = 2*S.card + U.card

omit [Fintype ι] in
lemma greedy (J : Finset ι) (E : ι → ι → Prop) (hne : ∀ i w, E i w → i ≠ w) :
    ∃ S U : Finset ι, ∃ τ : ι → ι, Match J S U τ E := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases h : ∃ i ∈ J, ∃ w ∈ J, E i w
    · obtain ⟨i,hi,w,hw,he⟩ := h
      have hne' := hne i w he
      let A := (J.erase i).erase w
      have hw' : w ∈ J.erase i := mem_erase.mpr ⟨hne'.symm,hw⟩
      have hA : A ⊆ J := (erase_subset _ _).trans (erase_subset _ _)
      have hi' : i ∉ A := fun h => notMem_erase _ _ (mem_of_mem_erase h)
      obtain ⟨S,U,τ,hτ⟩ := ih A (ssubset_iff_of_subset hA |>.mpr ⟨i,hi,hi'⟩)
      have his : i ∉ S := fun hi => hi' (hτ.src hi)
      have hwi (a) (ha : a ∈ S) : τ a ≠ w := (mem_erase.mp (hτ.dst a ha)).1
      refine ⟨insert i S,U,update τ i w,insert_subset hi (hτ.src.trans hA),?_,?_,?_,
        hτ.left.trans hA,hτ.stop,?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · rwa [Function.update_self]
        rw [Function.update_of_ne (ne_of_mem_of_not_mem ha his)]
        exact hA (hτ.dst _ ha)
      · intro a ha b hb hab
        change a ∈ insert i S at ha
        change b ∈ insert i S at hb
        rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
        · rfl
        · rw [Function.update_self,Function.update_of_ne (ne_of_mem_of_not_mem hb' his)] at hab
          exact (hwi _ hb' hab.symm).elim
        · rw [Function.update_self,Function.update_of_ne (ne_of_mem_of_not_mem ha' his)] at hab
          exact (hwi _ ha' hab).elim
        rw [Function.update_of_ne (ne_of_mem_of_not_mem ha' his),
          Function.update_of_ne (ne_of_mem_of_not_mem hb' his)] at hab
        exact hτ.inj ha' hb' hab
      · intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · rwa [Function.update_self]
        rw [Function.update_of_ne (ne_of_mem_of_not_mem ha his)]
        exact hτ.use _ ha
      rw [card_insert_of_notMem his]
      have hx := hτ.count
      have h₁ : A.card+1 = (J.erase i).card := card_erase_add_one hw'
      have h₂ := card_erase_add_one hi
      omega
    push Not at h
    exact ⟨∅,J,id,empty_subset _,by simp,by simp,by simp,Subset.rfl,h,by simp⟩

end Bulk.Marina
