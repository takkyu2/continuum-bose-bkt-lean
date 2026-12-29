module

public import Bulk.MarinaSpatial

/-! # Simultaneous thinning at the initial, terminal and one interior time -/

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

open Wire (mark mark_and mark_imp mark_nn mark_union mark_or mark_true mark_false)
variable {J₀ U₀ : Finset ι} {τ : ι → ι}

variable {F₀ : Vec Space n → ℝ≥0∞} {w : Fin (j+1)}

def short (σ : Perm ι) (k : ℕ) := univ.filter fun i => (orbit σ i).card ≤ k

def active (σ : Perm ι) (k : ℕ) := (short σ k)ᶜ

lemma mem_active : i₀ ∈ active σ k ↔ k < (orbit σ i₀).card := by simp [active,short]

lemma combine (J J' : Finset (Fin n)) (h : (Jᶜ.card:ℝ≥0∞) ≤ U)
    (h' : (J'ᶜ.card:ℝ≥0∞) ≤ V) : ((J ∩ J')ᶜ.card:ℝ≥0∞) ≤ U+V := by
  rw [compl_inf]
  refine le_trans ?_ (add_le_add h h')
  exact_mod_cast card_union_le Jᶜ J'ᶜ

def stays (π : Perm (Fin n)) (L s : ℝ) (Y : Paths n j) :=
  univ.filter fun i => 1 < (orbit π i).card →
    ¬Canal.Escapes L s (Fairway.take 1 π i Y) (Y (path π i 1) 0)

lemma stays_loss (G : Model (Leg j)) (π : Perm (Fin n)) (L s : ℝ) (Y : Paths n j) :
    ((stays π L s Y)ᶜ.card:ℝ≥0∞) ≤ escapes G L s π Y := by
  let J := (stays π L s Y)ᶜ
  have he : (J.card:ℝ≥0∞) = ∑ _i ∈ J, (1:ℝ≥0∞) := by simp
  refine he.le.trans (le_trans (sum_le_sum fun i hi => ?_) (sum_le_sum_of_subset (subset_univ J)))
  have hi' : 1 < (orbit π i).card ∧
      Canal.Escapes L s (Fairway.take 1 π i Y) (Y (path π i 1) 0) := by
    simpa [J,stays] using hi
  refine le_trans ?_ (remember G (Fairway.far (k:=0) L s) hi'.1 Y)
  simp only [Fairway.far,flag,ite_eq_left hi'.2,le_refl]

lemma stays_at {i : Fin n} (hi : i ∈ stays π L s Y) (hl : 1 < (orbit π i).card) :
    torusNorm L (Y (π i) 0-Y i 0) ≤ s ∧ ∀ w, torusNorm L (Y i w-Y i 0) ≤ s := by
  have he := (mem_filter.mp hi).2 hl
  simp only [Canal.Escapes,Fairway.take,Fin.val_zero,Sail.step,Sail.zero] at he
  exact ⟨le_of_not_gt fun h => he (.inr h),fun w => le_of_not_gt fun h => he (.inl ⟨0,w,h⟩)⟩

lemma stays_end {i : Fin n} (hi : i ∈ stays π L s Y) (hs : 0 ≤ s) :
    torusNorm L (Y (π i) 0-Y i 0) ≤ s := by
  rcases lt_or_ge 1 (orbit π i).card with h|h
  · exact (stays_at hi h).1
  have he : π i = i := Finset.card_le_one.mp h _
    ((BoseGas2D.Gas.Tag.mem ..).mpr (by simpa [Sail.step] using Sail.cycle π 1 i))
    _ ((BoseGas2D.Gas.Tag.mem ..).mpr (by simpa using Sail.cycle π 0 i))
  rw [he,sub_self]
  exact (Choice.torusNorm_le L 0 0).trans (by simpa [period_zero])

lemma transfer (hh : Sandflat.Covers L b F₀) (π : Perm (Fin n)) (P : Vec Space n) :
    ∃ J : Finset (Fin n), Spaced L b J (fun i => P (π i)) ∧
      (Jᶜ.card:ℝ≥0∞) ≤ F₀ P := by
  obtain ⟨J,hj,hc⟩ := hh P
  let S := J.image π.symm
  have hs (i) (hi : i ∈ S) : π i ∈ J := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    rwa [Equiv.apply_symm_apply]
  refine ⟨S,fun i hi w hw hn => hj _ (hs _ hi) _ (hs _ hw) (π.injective.ne hn),?_⟩
  unfold S
  rw [card_compl,card_image_of_injective _ π.symm.injective,← card_compl]
  exact hc

end Bulk.Marina
