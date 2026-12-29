module

public import Bulk.SoundExposure

/-! # Comparison of two distant strips to independent free paths -/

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

lemma distant (hv : IsRepulsive v) (hg : Guard v C H) (hL : 0 < L) (hh : 0 < h)
    (hR : 0 < R) (hr : H ≤ R/4) (hs : s ≤ R/4) (hw : ∀ X y, W X y ≤ 1) :
    (localSource L h R s o W hm).remote
      (fun X Y => ENNReal.ofReal (cross (gas hv hL hh j) X Y)) ≤
    size R * ENNReal.ofReal (((k+1:ℕ):ℝ)^2 * duration h j * strength v) := by
  let D := localSource L h R s o W hm
  let G := gas hv hL hh j
  refine le_trans ?_ (mul_le_mul_left (strip_mass (s:=s) (o:=o) (hm:=hm) hL hh hR hw) _)
  rw [← lintegral_mul_const _ D.weightSum_meas]
  refine lintegral_mono fun X => ?_
  have he : Measurable fun Y : Paths (k+1) j => ENNReal.ofReal (cross G X Y) :=
    (apply₂ (cross_meas G _ _) measurable_const measurable_id).ennreal_ofReal
  simp only [mul_assoc]
  erw [lintegral_const_mul _ (D.weightSum_meas.mul he)]
  refine mul_le_mul_right ?_ _
  simp_rw [cross_sym G X]
  refine (fixed (hm:=hm) hv hg hL hh hr hs hw X).trans (ENNReal.ofReal_le_ofReal ?_)
  have ht := duration_pos hh j
  have hi := strength_nn v
  have hu : (∑ i, fraction L R o (X i)) ≤ (k+1:ℕ) :=
    (sum_le_sum (fun i _ => fraction_le _ _ _ (X i))).trans_eq (by simp)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
    (mul_nonneg ht.le hi)) (Nat.cast_nonneg (k+1))) ?_
  exact le_of_eq (by ring)

end Bulk.Sound
