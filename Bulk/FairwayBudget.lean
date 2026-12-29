module

public import Bulk.FairwayBound

/-! # Free, broadened and disk bounds for the two marginals -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fairway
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


open Cove (Vec)
open Deck (Follows flag Front Back)
open Sail (path)
open Canal (chain law)
open Breakers (Z)
open BoseGas2D.Gas (pairSum_comp)
open Classical
variable {G : Model (Leg j)} {r₀ : Perm ι} {i₀ w₀ : ι} {F : Paths k j → Space → ℝ≥0∞}
    {e : Deck.Map (Fin n) (k+1) 1} {hn : n = 1*(k+1+1)+p} {σ : Perm (Back 1 p)}
    {Q : Vec Space (1+p)} {P : Vec Space 1} {D₀ : Space → Space → ℝ≥0∞}

variable {W : Paths (k+1) j → Space → ℝ≥0∞} {D : Paths (1+p) j}
open Anchor (apply₂)

open Inward (duration)
open BoseGas2D.Gas.LoopBounds (blocks blockNext)
open Inlet Cut Unfold

lemma Budget.mono {K M : Space → Space → ℝ≥0∞} (hb : Budget L K U)
    (h : ∀ x y, M x y ≤ K x y) : Budget L M U :=
  ⟨fun x => (lintegral_mono (h x)).trans (hb.row x),
   fun y => (lintegral_mono (fun x => h x y)).trans (hb.col y)⟩

lemma Budget.min (h₁ : Budget L D₀ U) (h₂ : Budget L D₀ V) : Budget L D₀ (min U V) :=
  ⟨fun x => le_min (h₁.row x) (h₂.row x),fun y => le_min (h₁.col y) (h₂.col y)⟩

lemma mirror (hs : ∀ x y, D₀ x y = D₀ y x) (hr : ∀ x, (∫⁻ y, D₀ x y ∂box L) ≤ U) :
    Budget L D₀ U :=
  ⟨hr,fun y => le_trans (lintegral_mono fun x => (hs x y).le) (hr y)⟩

lemma heat_budget (hL : 0 < L) (ht : 0 < t) (U : ℝ≥0∞) :
    Budget L (fun x y => U * hop L t x y) U := by
  refine mirror (fun x y => ?_) fun x => ?_
  · rw [hop,hop,pheat_sub_comm]
  rw [lintegral_const_mul _ (by fun_prop),lintegral_hop hL ht,mul_one]

lemma disk_budget (hL : 0 < L) (hs : 0 < s) (U : ℝ≥0∞) :
    Budget L (fun x y => U * Lagoon.disk L s x y) (U * ENNReal.ofReal (64*s^3)) := by
  refine mirror (fun x y => ?_) fun x => ?_
  · have he : Shoal.Inside L s x y ↔ Shoal.Inside L s y x := by
      rw [Shoal.Inside,Shoal.Inside,Choice.torusNorm_sub_comm]
    simp only [Lagoon.disk,he]
  rw [lintegral_const_mul _ (show Measurable (Lagoon.disk L s x) by fun_prop)]
  exact mul_le_mul_right (Lagoon.volume_inner hL hs x) _

lemma basic (hL : 0 < L) (hT : 0 < T) (hW : ∀ X y, W X y ≤ 1) : budget L T W 1 := by
  have ht : 0 < ((k+1:ℕ):ℝ)*(1/T) := by positivity
  unfold budget
  refine (heat_budget hL ht 1).mono fun x y => ?_
  refine (kernel_le hL (h:=(1/T)/(j+1)) (by positivity) hW _ _).trans_eq ?_
  rw [one_mul,Inshore.mesh_time hT j]

end Bulk.Fairway
