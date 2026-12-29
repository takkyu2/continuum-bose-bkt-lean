module

public import Bulk.SoundRate
public import Bulk.DepotPotential

/-! # Partitioning the energy and field of a marked cycle into strips -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gulf
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds
open Half hiding fraction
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

open Anchor (apply₂)
open Canal (bridge)
variable {W W' : Paths (k+1) j → Space → ℝ≥0∞} {K₀ : Space → Space → ℝ≥0∞}

open Shoal (Inside)
open Lagoon (disk)
open Inward (duration)
open Metric (ball)
variable {ρ B₀ : ℝ}

open ChannelLoop (Source)
open Fjord (door gate size)
open Inward (duration_pos Guard potential potential_meas phase)
open Canal (chain)
open BoseGas2D.Gas.LoopBounds (lintegral_blocks lintegral_pi_succ lintegral_pi_zero)
variable {hm : Measurable (Function.uncurry W)} {F : Leg a → ℝ≥0∞}

open Sound (fraction localSource cross base)
open Shore (dens)
open BoseGas2D.Gas (pairSum_comp)
open BoseGas2D.Gas.LoopBounds (links_blocks)
variable {Z : Paths (l+1) j} {Y₀ : Paths p j} {γ e a₀ : ℝ}

lemma amounts (hl : l = m*k) (Z : Paths l j) (f : Leg j → ℝ) :
    amt f Z = ∑ i, amt f (blocks hl Z i) := by
  let e := (finProdFinEquiv (m:=m) (n:=k)).trans (finCongr hl.symm)
  unfold amt
  rw [← Equiv.sum_comp e (fun i => f (Z i)),Fintype.sum_prod_type]
  rfl

lemma fields (hl : l = m*k) (G : Model (Leg j)) (Z : Paths l j) :
    field G Z = ∑ i, field G (blocks hl Z i) := by
  funext z
  rw [_root_.Finset.sum_apply]
  exact amounts hl Z (G.E z)

lemma joined (hl : l = m*k) (G : Model (Leg j)) (Z : Paths l j) (Y : Paths p j) :
    amt (field G Z) Y = ∑ i, cross G (blocks hl Z i) Y := by
  rw [fields hl]
  unfold amt
  simp only [_root_.Finset.sum_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => Sound.cross_sym G Y _

lemma internal (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h)
    (hl : l = m*k) (Z : Paths l j) :
    let G := gas hv hL hh j
    pairSum G.E Z = (∑ i, pairSum G.E (blocks hl Z i)) + pairSum (cross G) (blocks hl Z) := by
  intro G
  let e := (finProdFinEquiv (m:=m) (n:=k)).trans (finCongr hl.symm)
  rw [← pairSum_comp (E:=G.E) e Z]
  exact Depot.pairs v L h (Kernel.cutoff hv hL) (blocks hl Z)

lemma arrival (L h : ℝ) (X Y : Paths (k+1) j) :
    chain (hop L h) (Y 0 0) X = blockKernel (blockKernel (hop L h)) X Y := by
  change (∏ i, blockKernel (hop L h) (X i) (blockNext X (fun _ _ => Y 0 0) i)) = _
  refine prod_congr rfl fun i _ => ?_
  rw [blockKernel_eq_arc,blockKernel_eq_arc]
  unfold blockNext
  split <;>rfl

lemma door_one (hR : 0 < R) (hs : s ≤ R/4) {X : Paths (k+1) j}
    (hz : gate L R s o W X y ≠ 0) (i : Fin (k+1)) :
    fraction L R o (X i) = 1 := by
  have ht (u : Fin (j+1)) : Inside L R o (X i u) :=
    Cane.inside_mono (Sound.within hs hz i u) (by linarith)
  simp [fraction,Sound.indicator,ht];positivity

def ref (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (j q k : ℕ)
    (R s : ℝ) (o : Space) :=
  localSource L h R s o (paid (gas hv hL hh j) q (k+1)) (Strait.paid_meas ..)

lemma root (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (hR : 0 < R) (hs : s ≤ R/4)
    (hl : l+1 = (n+1)*(k+1)) (Z : Paths (l+1) j)
    (hz : (ref hv hL hh j q k R s o).law (n+1) (blocks hl Z) ≠ 0) :
    fraction L R o (Z 0) = 1 := by
  let P := blocks hl Z
  let D := ref hv hL hh j q k R s o
  have hx : D.kernel.1 (P 0) (P (finRotate _ 0)) ≠ 0 := by
    intro he
    apply hz
    change (∏ i, D.kernel.1 (P i) (P (finRotate _ i))) = 0
    exact prod_eq_zero (mem_univ (0 : Fin (n+1))) he
  have hz' := (mul_ne_zero_iff.mp (show chain (hop L h) (P (finRotate _ 0) 0 0) (P 0) *
      gate L R s o (paid (gas hv hL hh j) q (k+1)) (P 0) (P (finRotate _ 0) 0 0) ≠ 0
        from hx)).2
  have he : P 0 0 = Z 0 := by unfold P blocks;congr 1
  rw [← he]
  exact door_one hR hs hz' 0

end Bulk.Gulf
