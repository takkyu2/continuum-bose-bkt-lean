module

public import Bulk.MarinaStay

/-! # The three separated lists and their mean loss -/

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

variable {F₀ : Vec Space n → ℝ≥0∞} {w : Fin (j+1)} {l₀ : Fin n}
open Surfside (pivot reward Within)
open Porch (slice)

structure Fit (L b s : ℝ) (w : Fin (j+1)) (π : Perm (Fin n)) (Y : Paths n j)
    (J : Finset (Fin n)) : Prop where
  fst : Spaced L b J (fun i => Y i 0)
  last : Spaced L b J (fun i => Y (π i) 0)
  mid : Spaced L b J (fun i => Y i w)
  short : J ⊆ stays π L s Y

def loss (G : Model (Leg j)) (L s : ℝ) (F : Vec Space n → ℝ≥0∞) (w : Fin (j+1))
    (π : Perm (Fin n)) (Y : Paths n j) :=
  slice F 0 π Y + slice F 0 π Y + slice F w π Y + escapes G L s π Y

lemma loss_meas (G : Model (Leg j)) (L s : ℝ) (hf : Measurable F₀)
    (w : Fin (j+1)) (π : Perm (Fin n)) : Measurable (loss G L s F₀ w π) :=
  (((Porch.slice_meas hf 0 π).add (Porch.slice_meas hf 0 π)).add (Porch.slice_meas hf w π)).add
    (Fairway.escapes_meas ..)

lemma trim (G : Model (Leg j)) (s : ℝ) (hc : Sandflat.Covers L b F₀) (w : Fin (j+1))
    (π : Perm (Fin n)) (Y : Paths n j) :
    ∃ J, Fit L b s w π Y J ∧ (Jᶜ.card:ℝ≥0∞) ≤ loss G L s F₀ w π Y := by
  obtain ⟨J₀,h₀,h₀'⟩ := hc (fun i => Y i 0)
  obtain ⟨J₁,h₁,h₁'⟩ := transfer hc π (fun i => Y i 0)
  obtain ⟨J₂,h₂,h₂'⟩ := hc (fun i => Y i w)
  refine ⟨_,⟨h₀.mono ?_,h₁.mono ?_,h₂.mono ?_,inter_subset_right⟩,
    combine _ _ (combine _ _ (combine J₀ J₁ h₀' h₁') h₂') (stays_loss G π L s Y)⟩
  · exact inter_subset_left.trans (inter_subset_left.trans inter_subset_left)
  · exact inter_subset_left.trans (inter_subset_left.trans inter_subset_right)
  · exact inter_subset_left.trans inter_subset_right

lemma pay_loss (G : Model (Leg j)) (s : ℝ) (hf : Measurable F₀)
    (h₁ : ∀ w : Fin (j+1), part G n (slice F₀ w) ≤ U)
    (h₂ : part G n (escapes G L s) ≤ U) (w : Fin (j+1)) :
    part G n (loss G L s F₀ w) ≤ 4*U := by
  have hm : ∀ π, Measurable (slice (j:=j) F₀ 0 π) := Porch.slice_meas hf _
  let A (π : Perm (Fin n)) (Y : Paths n j) := slice F₀ 0 π Y + slice F₀ 0 π Y
  have hA (π) : Measurable (A π) := (hm π).add (hm π)
  have hB (π) : Measurable (fun Y => A π Y + slice F₀ w π Y) :=
    (hA π).add (Porch.slice_meas hf w π)
  unfold loss
  erw [part_add G n _ (escapes G L s) hB,part_add G n _ (slice F₀ w) hA,
    part_add G n _ (slice F₀ 0) hm]
  exact (add_le_add (add_le_add (add_le_add (h₁ 0) (h₁ 0)) (h₁ w)) h₂).trans_eq (by ring)

def Clean (G : Model (Leg j)) (L b s ε : ℝ) (w : Fin (j+1)) (n : ℕ) :=
  ∃ F : Perm (Fin n) → Paths n j → ℝ≥0∞, (∀ π, Measurable (F π)) ∧
    (∀ π Y, ∃ J, Fit L b s w π Y J ∧ (Jᶜ.card:ℝ≥0∞) ≤ F π Y) ∧
    part G n F ≤ ENNReal.ofReal (4*ε*n) * Z G n

lemma clean (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hn : 1 < n)
    (hz : Fairway.Ratios v L T x n) (hA : 0 ≤ A) (ha : 4*(Canal.rate A*Real.exp x) ≤ ε)
    (hs : Sandflat.Sparse hv hL hT b ε n) :
    ∀ᶠ j in atTop, ∀ w, Clean (mesh hv hL hT j) L b (A*√(1/T)) ε w n := by
  obtain ⟨F,hf,hc,h⟩ := hs
  filter_upwards [h,Fairway.escapes_mean hv hL hT hA hn hz ha] with j hj he
  intro w
  refine ⟨loss (mesh hv hL hT j) L (A*√(1/T)) F w,loss_meas _ _ _ hf w,trim _ _ hc w,?_⟩
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat,mul_assoc]
  exact pay_loss _ _ hf hj he w

end Bulk.Marina
