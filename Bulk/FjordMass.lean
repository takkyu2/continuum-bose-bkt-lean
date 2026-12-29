module

public import Bulk.FjordCore

/-! # Volume average of the confined paid kernel -/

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

def share := Spread.vol 1/8192

lemma share_pos : 0 < share := div_pos (Spread.vol_pos one_pos) (by norm_num)

def size (R : ℝ) := ENNReal.ofReal (64*R^3)

lemma size_pos (hR : 0 < R) : 0 < size R := ENNReal.ofReal_pos.mpr (by positivity)

lemma door_size (hL : 0 < L) (hR : 0 < R) (o : Space) :
    ∫⁻ y, door L R o y ∂box L ≤ size R := by
  exact (Lagoon.volume_inner hL (half_pos hR) o).trans (ENNReal.ofReal_le_ofReal (by
    gcongr;linarith))

lemma margin (hb : 0 < b) (h : Canal.rate D ≤ b/2)
    (he : ENNReal.ofReal b ≤ U + ENNReal.ofReal (Canal.rate D)) :
    ENNReal.ofReal (b/2) ≤ U := by
  have h₁ : ENNReal.ofReal (b/2) + ENNReal.ofReal (b/2) ≤ U + ENNReal.ofReal (b/2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]
    exact he.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal h))
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h₁

lemma total_low (hL : 0 < L) (hh : 0 < h) (hD : 0 ≤ D)
    (hm : Measurable (Function.uncurry W)) (hw : ∀ X y, W X y ≤ 1) (hs : Sym L W)
    (hR : 0 < R) (ho : ball o R ⊆ cell L)
    (ht : D*√(((k+1:ℕ):ℝ)*duration h j) ≤ R/4)
    (hb : 0 < b) (hr : Canal.rate D ≤ b/2)
    (he : ENNReal.ofReal b ≤ ∫⁻ z, kernel L h W 0 z ∂box L) :
    let s := D*√(((k+1:ℕ):ℝ)*duration h j)
    ENNReal.ofReal (share*b)*size R ≤
      ∫⁻ y, ∫⁻ z, kernel L h (gate L R s o W) y z ∂box L ∂box L := by
  intro s
  have h₁ : ENNReal.ofReal (share*b)*size R = ∫⁻ _ : Space in ball o (R/4),
      ENNReal.ofReal (b/2) := by
    have := share_pos
    rw [setLIntegral_const,Brook.ball_mass _ (by positivity),size,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    unfold share;congr 1;ring
  rw [h₁]
  refine le_trans ?_ (lintegral_mono_set ((Metric.ball_subset_ball
    (by linarith : R/4 ≤ R)).trans ho))
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  have hy' : Inside L (R/4) o y := by
    rw [Metric.mem_ball,dist_eq_norm] at hy
    refine lt_of_le_of_lt ?_ hy
    simpa only [period_zero,add_zero] using Choice.torusNorm_le L (y-o) 0
  exact margin hb hr (he.trans (preserved_row hL hh hD hm hw hs hR hy' ht))

end Bulk.Fjord
