module

public import Bulk.ChannelLoopBill
public import Bulk.FjordForm

/-! # Physical strip and its terminal kernel -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sound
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

abbrev base (L : ℝ) (k j : ℕ) := Measure.pi fun _ : Fin k => cellLegs L j

lemma flatten (ha : a+1 = (k+1)*(j+1)) (L : ℝ) (F : Paths (k+1) j → ℝ≥0∞) :
    (∫⁻ X, F X ∂base L (k+1) j) = ∫⁻ w, F (blocks ha w) ∂cellLegs L a :=
  lintegral_blocks (ν:=box L) ha F

lemma pin (L : ℝ) (hf : Measurable F) (hg : Measurable g') :
    (∫⁻ w, F w * g' (w 0) ∂cellLegs L a) =
      ∫⁻ y, (∫⁻ w, F w ∂Canal.pinned y L a) * g' y ∂box L := by
  rw [lintegral_cellLegs L (F:=fun w : Leg a => F w * g' (w 0)) (by fun_prop)]
  refine lintegral_congr fun y => ?_
  rw [Canal.start y L hf]
  simp only [Fin.cons_zero]
  exact lintegral_mul_const _ (hf.comp (by fun_prop))

lemma carry_joint (hm : Measurable (Function.uncurry W)) (L h : ℝ) :
    Measurable (fun p : Paths (k+1) j × Space => Fairway.carry L h W p.2 p.1) := by
  refine Measurable.mul ?_ hm
  unfold chain
  simp only [blockKernel]
  refine measurable_fun_prod _ fun i _ => measurable_fun_prod _ fun u _ =>
    measurable_hop _ _ (by fun_prop) (Harbor.next_meas (by fun_prop) ?_ u)
  unfold blockNext
  split <;> fun_prop

def source (L h : ℝ) (W : Paths (k+1) j → Space → ℝ≥0∞)
    (hm : Measurable (Function.uncurry W)) : Source (base L (k+1) j) (box L) where
  start X := X 0 0
  wt X y := Fairway.carry L h W y X
  mat := Fjord.form L h W hm
  point := by fun_prop
  weight := carry_joint hm L h
  dis := by
    intro y F hf
    rw [flatten (width k j)]
    simp_rw [Canal.first]
    exact pin L ((Fairway.carry_meas hm _ _ y).comp (Canal.blocks_meas _)) hf

def localSource (L h R s : ℝ) (o : Space) (W : Paths (k+1) j → Space → ℝ≥0∞)
    (hm : Measurable (Function.uncurry W)) :=
  source L h _ (Fjord.gate_meas hm L R s o)

lemma first_bound (hw : ∀ X y, W X y ≤ 1) (X : Paths (k+1) j) (y : Space) :
    (localSource L h R s o W hm).wt X y ≤
      chain (hop L h) y X * door L R o (X 0 0) := by
  refine mul_le_mul_right ?_ _
  unfold gate
  exact (mul_le_of_le_one_right' (Fjord.calm_le hw ..)).trans
    (mul_le_of_le_one_right' (Fjord.door_fin ..))

lemma free_bound (hw : ∀ X y, W X y ≤ 1) (X : Paths (k+1) j) (y : Space) :
    (localSource L h R s o W hm).wt X y ≤ chain (hop L h) y X :=
  mul_le_of_le_one_right' (Fjord.gate_le hw ..)

end Bulk.Sound
