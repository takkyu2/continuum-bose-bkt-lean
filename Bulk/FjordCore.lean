module

public import Bulk.FjordGate

/-! # A lower bound for the retained row at a point in the inner ball -/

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

lemma inner (hy : Inside L (R/4) o y) (hs : s ≤ R/4) (he : ¬Inside L (R/2) o z) :
    s < torusNorm L (z-y) := by
  have h := Survive.torusNorm_add_le L (z-y) (y-o)
  rw [sub_add_sub_cancel] at h
  unfold Inside at *
  linarith

lemma calm_zero (hm : Measurable (Function.uncurry W)) (h : ℝ)
    (hz : s < torusNorm L (z-y)) : kernel L h (calm L s W) y z = 0 := by
  have hf : Measurable fun w : Leg (Fairway.span k j) =>
      LoopBounds.arc L h h z w * calm L s W (blocks (width k j) w) z :=
    (measurable_arc L h h measurable_const measurable_id).mul
      (apply₂ (calm_meas hm L s) (Canal.blocks_meas (width k j)) measurable_const)
  rw [Fairway.kernel_eq,bridge,Canal.start _ _ hf]
  simp [calm,Canal.Escapes,Canal.first,hz]

lemma kept (hm : Measurable (Function.uncurry W)) (h : ℝ) (hR : 0 < R)
    (hy : Inside L (R/4) o y) (hs : s ≤ R/4) (z : Space) :
    kernel L h (gate L R s o W) y z = kernel L h (calm L s W) y z := by
  have hy' : Inside L (R/2) o y := Cane.inside_mono hy (by linarith)
  rw [gate_eq hm,door,disk,ite_eq_left hy',one_mul]
  by_cases he : Inside L (R/2) o z
  · rw [disk,ite_eq_left he,one_mul]
  rw [calm_zero hm h (inner hy hs he),mul_zero]

lemma preserved_row (hL : 0 < L) (hh : 0 < h) (hD : 0 ≤ D)
    (hm : Measurable (Function.uncurry W)) (hw : ∀ X y, W X y ≤ 1) (hs : Sym L W)
    (hR : 0 < R) (hy : Inside L (R/4) o y)
    (ht : D*√(((k+1:ℕ):ℝ)*duration h j) ≤ R/4) :
    let s := D*√(((k+1:ℕ):ℝ)*duration h j)
    (∫⁻ z, kernel L h W 0 z ∂box L) ≤
      (∫⁻ z, kernel L h (gate L R s o W) y z ∂box L) + ENNReal.ofReal (Canal.rate D) := by
  intro s
  rw [← Uniform.row (uniform hL h hm hs) hL (Fairway.kernel_meas hm _ _) y]
  rw [lintegral_congr (kept (s:=s) hm h hR hy ht)]
  refine le_trans (lintegral_mono (μ:=box L) (cut hm hw L s h y)) ?_
  have hm' : Measurable (kernel L h (calm L s W) y) :=
    apply₂ (Fairway.kernel_meas (calm_meas hm L s) L h) measurable_const measurable_id
  rw [lintegral_add_left hm']
  exact add_le_add le_rfl ((Fairway.far_budget hL hh hD k j).row y)

end Bulk.Fjord
