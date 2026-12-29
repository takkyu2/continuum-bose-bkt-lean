module

public import Bulk.FairwayError
public import Bulk.FairwayPrice

/-! # Physical bound, uniform over all weights on a fixed number of legs -/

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

lemma error_zero (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (p : ℕ) (hu : U ≠ ∞) :
    Tendsto (fun j => sumPay L p (fun _ _ => U)
      (gap (wrap L (meshMap hv hL t (1+p) j)) (wrap L (lifted v L t)))) atTop (𝓝 0) := by
  refine gap_zero hL (fun j => wrap_meas (mesh_meas hv hL _ _ j) L)
    (Half.heat hv hL ht (1+p)).2 ?_ (ENNReal.pow_ne_top (n:=1+p) (pheat_ne_top hL ht 0))
    (wrap_lim hL ht (mesh_bound hv hL ht _) (Bay.limit_steps hv hL ht)) hu
  exact fun j P Q => (tsum_le_tsum fun _ => mesh_bound hv hL ht _ j _ _).trans
    (wrap_free hL ht P Q)

def budget (L T : ℝ) (W : Paths (k+1) j → Space → ℝ≥0∞) (U : ℝ≥0∞) :=
  Budget L (kernel L ((1/T)/(j+1)) W) U

lemma bound (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hn : k+1 < n) (hu : 0 < U) :
    ∀ᶠ j in atTop, ∀ (W : Paths (k+1) j → Space → ℝ≥0∞) (S : ℝ≥0∞),
      Measurable (Function.uncurry W) → (∀ X y, W X y ≤ 1) → budget L T W S →
      let G := Inshore.mesh hv hL hT j
      part G n (charge G W) ≤ 2*S*((n-(k+1):ℕ):ℝ≥0∞)*Surf.Z v L T (n-(k+1)) + U := by
  let p := n-(k+1+1)
  have hn' : n = 1*(k+1+1)+p := by unfold p;omega
  have ht := one_div_pos.mpr hT
  have ht' : 0 < ((k+1:ℕ):ℝ)*(1/T) := by positivity
  have hg := error_zero hv hL ht p (pheat_ne_top hL ht' 0)
  filter_upwards [hg.eventually (gt_mem_nhds hu)] with j hj
  intro W S hW hw hb G
  let h := (1/T)/(j+1)
  have hh : 0 < h := by unfold h;positivity
  have hK : ∀ x y, kernel L h W x y ≤ pheat L ((k+1:ℕ)*(1/T)) 0 := by
    intro x y
    refine (kernel_le hL hh hw x y).trans ?_
    rw [show duration h j = 1/T from Inshore.mesh_time hT j]
    exact hop_le hL ht' _ _
  have hm := kernel_meas hW L h
  rw [show n-(k+1) = 1+p by omega]
  refine (pay_bound hv hL hh hW hn').trans ((gap_le (A:=wrap L (meshMap hv hL (1/T) (1+p) j))
    (B:=wrap L (lifted v L (1/T))) (Half.heat hv hL ht _).2 hm hK L).trans ?_)
  exact add_le_add (price hv hL hT _ hm hb) (le_of_lt hj)

end Bulk.Fairway
