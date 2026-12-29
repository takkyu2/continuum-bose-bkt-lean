module

public import Bulk.FjordCalm
public import Bulk.BrookScale

/-! # Symmetric restriction of an open block at both endpoints -/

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

open Anchor (apply₂)
open Canal (bridge)
variable {W W' : Paths (k+1) j → Space → ℝ≥0∞} {K₀ : Space → Space → ℝ≥0∞}

open Shoal (Inside)
open Lagoon (disk)
open Inward (duration)
open Metric (ball)
variable {ρ B₀ : ℝ}

def door (L R : ℝ) (o : Space) := disk L (R/2) o

def gate (L R s : ℝ) (o : Space) (W : Paths (k+1) j → Space → ℝ≥0∞)
    (X : Paths (k+1) j) (z : Space) :=
  door L R o (X 0 0)*door L R o z*calm L s W X z

lemma door_meas (L R : ℝ) (o : Space) : Measurable (door L R o) :=
  Lagoon.inner_meas _ _ measurable_const measurable_id

lemma door_fin (L R : ℝ) (o y : Space) : door L R o y ≤ 1 := by unfold door disk;split <;>simp

lemma gate_meas (hm : Measurable (Function.uncurry W)) (L R s : ℝ) (o : Space) :
    Measurable (Function.uncurry (gate L R s o W)) :=
  (((door_meas L R o).comp
    (f:=fun p : Paths (k+1) j × Space => p.1 0 0) (by fun_prop)).mul
    ((door_meas L R o).comp measurable_snd)).mul (calm_meas hm L s)

lemma gate_le (hw : ∀ X y, W X y ≤ 1) (L R s : ℝ) (o : Space) (X : Paths (k+1) j) (z : Space) :
    gate L R s o W X z ≤ 1 := by
  unfold gate
  exact (mul_le_mul' (mul_le_mul' (door_fin ..) (door_fin ..)) (calm_le hw ..)).trans_eq
    (by rw [one_mul,one_mul])

lemma gate_before (L R s : ℝ) (o : Space) (X : Paths (k+1) j) (z : Space) :
    gate L R s o W X z ≤ W X z := by
  refine (mul_le_of_le_one_left' (show door L R o (X 0 0)*door L R o z ≤ 1 from
    (mul_le_mul' (door_fin ..) (door_fin ..)).trans_eq (one_mul _))).trans ?_
  unfold calm;split;exact bot_le;exact le_rfl

lemma gate_eq (hm : Measurable (Function.uncurry W)) (L h R s : ℝ) (o y z : Space) :
    kernel L h (gate L R s o W) y z =
      door L R o y * door L R o z * kernel L h (calm L s W) y z := by
  have hf (V : Paths (k+1) j → Space → ℝ≥0∞) (hV : Measurable (Function.uncurry V)) :
      Measurable fun w : Leg (Fairway.span k j) =>
      LoopBounds.arc L h h z w * V (blocks (width k j) w) z :=
    (measurable_arc L h h measurable_const measurable_id).mul
      (apply₂ hV (Canal.blocks_meas (width k j)) measurable_const)
  rw [Fairway.kernel_eq,Fairway.kernel_eq,bridge,bridge,
    Canal.start _ _ (hf _ (gate_meas hm ..)),Canal.start _ _ (hf _ (calm_meas hm ..)),
    ← lintegral_const_mul' _ _ (show door L R o y*door L R o z ≠ ∞ from
      ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (door_fin ..))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (door_fin ..)))]
  refine lintegral_congr fun Z => ?_
  simp only [gate,Canal.first,Fin.cons_zero,mul_left_comm (LoopBounds.arc ..)]

lemma gate_sym (hL : 0 < L) (hm : Measurable (Function.uncurry W)) (hs : Sym L W)
    (h R s : ℝ) (o y z : Space) :
    kernel L h (gate L R s o W) y z = kernel L h (gate L R s o W) z y := by
  rw [gate_eq hm,gate_eq hm,mul_comm (door ..),Uniform.symm
    (uniform hL h (calm_meas hm L s) (calm_sym hs _)) y z]

end Bulk.Fjord
