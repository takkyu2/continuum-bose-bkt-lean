module

public import Bulk.FjordCell

/-! # Joint inversion of all endpoints and intermediate mesh coordinates -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fjord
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


open Unfold
open BoseGas2D.Gas.LoopBounds (blocks blockKernel blockNext)
open Inshore (gas mesh)
open Fairway (kernel width)
open Strait (paid)
open Deck (flag)
open Classical
variable {G : Model (Leg j)} {P Q : Leg j} {X' : ι → Leg j} {Y' : Paths n j}
    {x' y' z' : Space} {f g' : Space → ℝ≥0∞}

def Mirror (L : ℝ) (o y y' : Space) := ∃ u, y' = (o-y)-period L u

def Related (L : ℝ) (o : Space) (X X' : ι → Leg j) := ∀ i a, Mirror L o (X i a) (X' i a)

lemma plain (L : ℝ) (o y : Space) : Mirror L o y (o-y) := ⟨0,by rw [period_zero,sub_zero]⟩

lemma reduced (L : ℝ) (o y : Space) : Mirror L o y (flip L o y) := ⟨_,rfl⟩

lemma diff (hy : Mirror L o y y') (hz : Mirror L o z z') :
    ∃ u, y'-z' = -(y-z)+period L u := by
  obtain ⟨a,rfl⟩ := hy
  obtain ⟨b,rfl⟩ := hz
  exact ⟨b-a,by rw [period_sub];abel⟩

lemma dist (hy : Mirror L o y y') (hz : Mirror L o z z') :
    torusNorm L (y'-z') = torusNorm L (y-z) := by
  obtain ⟨u,hu⟩ := diff hy hz
  rw [hu,Unfold.torusNorm_add_period,Bulk.torusNorm_neg]

lemma heat (hy : Mirror L o y y') (hz : Mirror L o z z') (h : ℝ) :
    hop L h y' z' = hop L h y z := by
  obtain ⟨u,hu⟩ := diff hz hy
  rw [hop,hop,hu,pheat_add_period,pheat_neg]

lemma energy (v : Space → ℝ≥0∞) (h : ℝ) (m : ℕ) {P' Q' : Leg j}
    (hp : ∀ a, Mirror L o (P a) (P' a)) (hq : ∀ a, Mirror L o (Q a) (Q' a)) :
    legEnergy v L h m P' Q' = legEnergy v L h m P Q := by
  unfold legEnergy
  refine congrArg _ (sum_congr rfl fun a _ => ?_)
  obtain ⟨u,hu⟩ := diff (hp a) (hq a)
  rw [hu,pairValue_add_period,pairValue_neg]

lemma step (h : ℝ) {P' Q' : Leg j}
    (hp : ∀ a, Mirror L o (P a) (P' a)) (hq : ∀ a, Mirror L o (Q a) (Q' a)) :
    blockKernel (hop L h) P' Q' = blockKernel (hop L h) P Q := by
  refine prod_congr rfl fun a _ => heat (hp a) ?_ _
  unfold blockNext
  split
  · exact hp _
  exact hq _

lemma pairs (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (hr : Related L o X X') :
    pairSum (gas hv hL hh j).E X' = pairSum (gas hv hL hh j).E X := by
  unfold pairSum
  refine congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_)
  split
  · rfl
  exact energy _ _ _ (hr i) (hr l)

lemma density (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (hr : Related L o X X') (π : Perm ι) :
    Shore.dens (gas hv hL hh j).M (gas hv hL hh j).E π X' =
      Shore.dens (gas hv hL hh j).M (gas hv hL hh j).E π X := by
  rw [Shore.dens,Shore.dens,pairs hv hL hh hr]
  exact congrArg (· * _) (prod_congr rfl fun i _ => step h (hr i) (hr (π i)))

end Bulk.Fjord
