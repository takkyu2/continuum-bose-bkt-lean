module

public import Bulk.StraitLabels

/-! # Comparison with the same free short-cycle cost in the physical gas -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Strait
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
    {v : Space → ℝ≥0∞} {L T β t s h d b x R H c δ θ C ε α η K I B M u : ℝ}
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

open Fairway (take ids others due)
open BoseGas2D.Gas.Tag (mapped card_block)
variable {A : ℕ} {D : Paths (i+1) j} {X₀ : Paths k j}

open Inshore (mesh)
open Lagoon (turns)

theorem physical (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hd : 0 < d) (hR : Reverse C p) (hk : k*(d*(1/T)) ≤ K) (hc : 2*strength v*K ≤ C)
    (h₀ : turns L (1/T) q 0 0 ≤ ENNReal.ofReal (2*d)) (hq : 1 ≤ q) (hk' : q ≤ k)
    (hp : (p:ℝ)*(2*strength v)*(q*(d*(1/T))) ≤ 1) (hn : m+p*q ≤ N)
    (A j : ℕ) (H : ℝ) :
    let G := mesh hv hL hT j
    book G A m (left G q k H) ≤ book G A N (right G q k H) := by
  let h := (1/T)/((j:ℝ)+1)
  have hh : 0 < h := by unfold h;positivity
  have ht : Inward.duration h j = 1/T := Inshore.mesh_time hT j
  have he : turns L (Inward.duration h j) q 0 0 ≤ ENNReal.ofReal (2*d) := ht.symm ▸ h₀
  intro G
  refine change_book (δ:=(q:ℝ)*(2*d*(Inward.duration h j*strength v))) hR hq hk'
    (fun i hi D => ?_) ?_ hn A H
  · refine ⟨Inshore.control hv hL hh hd he (head k D)
      (rest_meas G k D) (rest_nn G hi D),?_⟩
    refine (Inshore.fee_bound hv hL hh hd he (head k D)).trans ?_
    rw [Fintype.card_fin,ht]
    refine le_trans ?_ hc
    have hs := strength_nn v
    linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ 2*strength v by positivity)]
  rw [ht]
  linarith only [hp]

end Bulk.Strait
