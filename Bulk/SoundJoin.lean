module

public import Bulk.SoundDistant

/-! # Flattening two adjacent strips into a single open chain -/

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

open Cabin (index crest stamp total)
variable {b' : ℕ} {F' : Paths (k+1) j → Paths (k+1) j → ℝ≥0∞}

lemma two {S : Type} [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ]
    {F : S → S → ℝ≥0∞} (hf : Measurable (Function.uncurry F)) :
    (∫⁻ X, ∫⁻ Y, F X Y ∂μ ∂μ) =
    ∫⁻ Z : Fin 2 → S, F (Z 0) (Z 1) ∂Measure.pi fun _ => μ := by
  have hF : Measurable fun Z : Fin 2 → S => F (Z 0) (Z 1) :=
    apply₂ hf (measurable_pi_apply _) (measurable_pi_apply _)
  rw [lintegral_pi_succ hF]
  refine lintegral_congr fun X => ?_
  change (∫⁻ Y, F X Y ∂μ) =
    ∫⁻ Z : Fin 1 → S, F X (Z 0) ∂Measure.pi fun _ => μ
  have h : Measurable fun Z : Fin 1 → S => F X (Z 0) :=
    apply₂ hf measurable_const (measurable_pi_apply _)
  rw [lintegral_pi_succ h]
  refine lintegral_congr fun Y => ?_
  rw [lintegral_pi_zero];rfl

def strip (ha : a+1 = (k+1)*(j+1)) (hb : b'+1 = (1+1)*(a+1))
    (i : Fin (1+1)) (w : Leg b') := blocks ha (blocks hb w i)

lemma strip_meas (ha : a+1 = (k+1)*(j+1)) (hb : b'+1 = (1+1)*(a+1)) (i : Fin (1+1)) :
    Measurable (strip ha hb i) :=
  (Canal.blocks_meas ha).comp ((measurable_pi_apply i).comp (Canal.blocks_meas hb))

lemma pair_flat (ha : a+1 = (k+1)*(j+1)) (hb : b'+1 = (1+1)*(a+1)) (L : ℝ)
    (hf : Measurable (Function.uncurry F')) :
    (∫⁻ X, ∫⁻ Y, F' X Y ∂base L (k+1) j ∂base L (k+1) j) =
      ∫⁻ w, F' (strip ha hb 0 w) (strip ha hb 1 w) ∂cellLegs L b' := by
  simp_rw [flatten ha]
  have hm : Measurable (Function.uncurry (fun X Y => F' (blocks ha X) (blocks ha Y))) :=
    hf.comp (((Canal.blocks_meas ha).comp measurable_fst).prodMk
      ((Canal.blocks_meas ha).comp measurable_snd))
  rw [two hm]
  exact flatten hb L (fun Z => F' (blocks ha (Z 0)) (blocks ha (Z 1)))

lemma double_arc (ha : a+1 = (k+1)*(j+1)) (hb : b'+1 = (1+1)*(a+1))
    (w : Leg b') (z : Space) :
    chain (hop L h) (strip ha hb 1 w 0 0) (strip ha hb 0 w) *
      chain (hop L h) z (strip ha hb 1 w) = LoopBounds.arc L h h z w := by
  unfold strip
  rw [Canal.first,Canal.arc_blocks,Canal.arc_blocks,← Canal.arc_blocks hb]
  change _ = ∏ i : Fin 2, blockKernel (hop L h) (blocks hb w i)
    (blockNext (blocks hb w) (fun _ _ => z) i)
  rw [Fin.prod_univ_two,blockKernel_eq_arc,blockKernel_eq_arc]
  rfl

lemma pair_open (ha : a+1 = (k+1)*(j+1)) (hb : b'+1 = (1+1)*(a+1))
    (hw : ∀ X y, W X y ≤ 1) (hf : Measurable (Function.uncurry F')) :
    (localSource L h R s o W hm).charge F' ≤
      ∫⁻ y, (∫⁻ z, bridge L h y z (fun w =>
        F' (strip ha hb 0 w) (strip ha hb 1 w)) ∂box L) * door L R o y ∂box L := by
  let D := localSource L h R s o W hm
  let f (X Y) := D.wt X (D.start Y) * D.weightSum Y * F' X Y
  have hF : Measurable (Function.uncurry f) :=
    (D.kernel.2.mul (D.weightSum_meas.comp measurable_snd)).mul hf
  refine le_trans (pair_flat ha hb L hF).le ?_
  rw [← integrate_arc L h (F:=fun w => F' (strip ha hb 0 w) (strip ha hb 1 w))
    (apply₂ hf (strip_meas ha hb _) (strip_meas ha hb _)) (Fjord.door_meas ..)]
  refine lintegral_mono fun w => ?_
  let X := strip ha hb 0 w
  let Y := strip ha hb 1 w
  change D.wt X (Y 0 0) * (∫⁻ z, D.wt Y z ∂box L) * F' X Y ≤ _
  rw [← lintegral_const_mul _ (D.meas Y),← lintegral_mul_const _ (by
    exact measurable_const.mul (D.meas Y)),← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_mono fun z =>
    (mul_le_mul_left (mul_le_mul' (first_bound hw X _) (free_bound hw Y _)) _).trans_eq ?_
  rw [← double_arc ha hb]
  unfold X Y strip
  simp only [Canal.first];ring

end Bulk.Sound
