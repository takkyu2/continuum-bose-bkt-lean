module

public import Bulk.FairwayStrip

/-! # An open kernel with a weight on the entire chain -/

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

def span (k j : ℕ) := k*(j+1)+j

lemma width (k j : ℕ) : span k j + 1 = (k+1)*(j+1) := by unfold span;ring

def kernel (L h : ℝ) (W : Paths (k+1) j → Space → ℝ≥0∞) (x y : Space) :=
  law (width k j) L (carry L h W y) x

lemma carry_meas (hW : Measurable (Function.uncurry W)) (L h : ℝ) (z : Space) :
    Measurable (carry L h W z) := by
  refine Measurable.mul ?_ (apply₂ hW measurable_id measurable_const)
  unfold chain
  simp only [blockKernel]
  refine measurable_fun_prod _ fun i _ => measurable_fun_prod _ fun u _ =>
    measurable_hop _ _ (by fun_prop) (Harbor.next_meas (measurable_pi_apply i) ?_ u)
  unfold blockNext
  split <;> fun_prop

lemma kernel_eq (L h : ℝ) (W : Paths (k+1) j → Space → ℝ≥0∞) (x y : Space) :
    kernel L h W x y =
      Canal.bridge L h x y (fun w => W (blocks (width k j) w) y) := by
  refine lintegral_congr fun w => ?_
  rw [carry,Canal.arc_blocks]

lemma kernel_meas (hW : Measurable (Function.uncurry W)) (L h : ℝ) :
    Measurable (Function.uncurry (kernel L h W)) := by
  change Measurable (fun z : Space × Space => kernel L h W z.1 z.2)
  simp only [kernel_eq,Canal.bridge]
  refine Inshore.pin_meas (x:=Prod.fst)
    (f:=fun z : Space × Space => fun w =>
      LoopBounds.arc L h h z.2 w * W (blocks (width k j) w) z.2) ?_ measurable_fst L
  exact (measurable_arc L h h (by fun_prop) measurable_snd).mul
    (apply₂ hW ((Canal.blocks_meas _).comp measurable_snd) (by fun_prop))

lemma kernel_le (hL : 0 < L) (hh : 0 < h) (hW : ∀ X y, W X y ≤ 1) (x y : Space) :
    kernel L h W x y ≤ hop L ((k+1:ℕ)*duration h j) x y := by
  rw [kernel_eq,← Cabin.total (width k j),duration,← Canal.mass hL hh x y (span k j)]
  exact lintegral_mono fun w => mul_le_mul_right (hW _ _) _

def bind (K : Space → Space → ℝ≥0∞) (P : Vec Space 1) (Q : Vec Space (1+p)) :=
  K (P 0) (Q (Keel.left 1 p 0))

lemma bind_meas (hK : Measurable (Function.uncurry D₀)) (p : ℕ) :
    Measurable (Function.uncurry (bind (p:=p) D₀)) :=
  apply₂ (F:=D₀) (f:=fun z : Vec Space 1 × Vec Space (1+p) => z.1 0)
    (g:=fun z => z.2 (Keel.left 1 p 0)) hK (by fun_prop) (by fun_prop)

def pay (L : ℝ) (K : Space → Space → ℝ≥0∞) (τ : Perm (Fin (1+p))) (B : Inlet.Map (1+p)) :=
  ∫⁻ P : Vec Space 1, ∫⁻ Q, bind K P Q * B Q (Harbor.ends P Q ∘ τ)
    ∂Measure.pi (fun _ => box L) ∂Measure.pi fun _ => box L

end Bulk.Fairway
