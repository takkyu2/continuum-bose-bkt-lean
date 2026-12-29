module

public import Bulk.SoundSeam

/-! # Energy of a pair separated by the seam -/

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

lemma per_leg (ha : a+1 = (k+1)*(j+1)) (hb : b'+1 = (1+1)*(a+1))
    (hv : Measurable v) (hg : Guard v C H) (hh : 0 < h)
    (hl : 2*√(duration h b') < L) (y : Space) (l : ℕ)
    (i w : Fin (k+1)) :
    openCost L h y (fun P => ENNReal.ofReal
      (legEnergy v L h l (strip ha hb 0 P i) (strip ha hb 1 P w))) ≤
      ENNReal.ofReal (duration h j * (C*crest (delay (duration h j) i w))) := by
  let X (u : Fin (j+1)) := index hb 0 (index ha i u)
  let Y (u : Fin (j+1)) := index hb 1 (index ha w u)
  have he (u) : phase h (Y u) - phase h (X u) = delay (duration h j) i w := seam ha hb _ _ _ _
  have ht (u) := touch hv hg hh hl y l (X u) (Y u) (by
    rw [he];exact delay_pos (duration_pos hh _) ..)
  simp only [he] at ht
  simp_rw [Surfside.energy v L hh]
  let F (u : Fin (j+1)) (P : Leg b') := ENNReal.ofReal h * potential v L l (P (X u)) (P (Y u))
  have hf (u) : Measurable (F u) :=
    measurable_const.mul (apply₂ (potential_meas hv L l) (measurable_pi_apply _)
      (measurable_pi_apply _))
  change openCost L h y (fun P => ∑ u, F u P) ≤ _
  rw [open_sum _ hf]
  simp only [F,open_mul ENNReal.ofReal_ne_top]
  refine (sum_le_sum fun u _ => mul_le_mul_right (ht u) _).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,ENNReal.ofReal_mul
    (duration_pos hh j).le,duration,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
    mul_assoc]

def cost (C β : ℝ) (k : ℕ) :=
  ∑ i : Fin k, ∑ w : Fin k, β * (C * crest (delay β i w))

lemma opened (ha : a+1 = (k+1)*(j+1)) (hb : b'+1 = (1+1)*(a+1))
    (hv : IsRepulsive v) (hg : Guard v C H) (hL : 0 < L) (hh : 0 < h)
    (hl : 2*√(duration h b') < L) (y : Space) :
    openCost L h y (fun P => ENNReal.ofReal (cross (gas hv hL hh j)
      (strip ha hb 0 P) (strip ha hb 1 P))) ≤
      ENNReal.ofReal (cost C (duration h j) (k+1)) := by
  let G := gas hv hL hh j
  let F (i w : Fin (k+1)) (P : Leg b') := G.E (strip ha hb 0 P i) (strip ha hb 1 P w)
  let A (i w : Fin (k+1)) := duration h j * (C*crest (delay (duration h j) i w))
  have hm (i w) : Measurable (F i w) := apply₂ G.pair
    ((measurable_pi_apply i).comp (strip_meas ha hb 0)) ((measurable_pi_apply w).comp
    (strip_meas ha hb 1))
  have hp (i w) : 0 ≤ A i w := mul_nonneg (duration_pos hh _).le (mul_nonneg hg.pos.le
    (Cabin.crest_pos (delay_pos (duration_pos hh _) _ _)).le)
  exact open_real (fun i P => ∑ w, F i w P) (fun i => measurable_fun_sum _ fun w _ => hm i w)
    (fun _ _ => sum_nonneg fun _ _ => G.pos ..) (fun i => ∑ w, A i w)
    (fun i => sum_nonneg fun w _ => hp i w) fun i => open_real (F i) (hm i) (fun _ _ => G.pos ..)
      (A i) (hp i) (per_leg ha hb hv.measurable hg hh hl y _ i)

lemma seam_cost (hv : IsRepulsive v) (hg : Guard v C H) (hL : 0 < L) (hh : 0 < h)
    (hR : 0 < R) (hl : 2*√(2*((k+1:ℕ):ℝ)*duration h j) < L) (hw : ∀ X y, W X y ≤ 1) :
    (localSource L h R s o W hm).charge
      (fun X Y => ENNReal.ofReal (cross (gas hv hL hh j) X Y)) ≤
    size R * ENNReal.ofReal (cost C (duration h j) (k+1)) := by
  let ha := width k j
  let hb := width 1 (Fairway.span k j)
  have hl' : 2*√(duration h (Fairway.span 1 (Fairway.span k j))) < L := by
    rw [total hb,total ha,← mul_assoc];norm_num;norm_num at hl;exact hl
  have hf : Measurable (Function.uncurry (fun X Y : Paths (k+1) j =>
      ENNReal.ofReal (cross (gas hv hL hh j) X Y))) := (cross_meas _ _ _).ennreal_ofReal
  refine (pair_open ha hb hw hf).trans ?_
  refine le_trans ?_ (mul_le_mul_left (Fjord.door_size hL hR o) _)
  rw [← lintegral_mul_const _ (Fjord.door_meas ..)]
  exact lintegral_mono fun y => (mul_le_mul_left (opened ha hb hv hg hL hh hl' y) _).trans_eq
    (mul_comm ..)

end Bulk.Sound
