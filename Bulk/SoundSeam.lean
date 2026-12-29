module

public import Bulk.SoundJoin

/-! # Time gap across one seam of the reference cycle -/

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

def delay (β : ℝ) (i w : Fin n) := (i.rev.val+w.val+1:ℝ)*β

lemma delay_pos (ht : 0 < β) (i w : Fin n) : 0 < delay β i w := by
  unfold delay;positivity

lemma seam (ha : a+1 = (k+1)*(j+1)) (hb : b'+1 = (1+1)*(a+1)) (h : ℝ)
    (i w : Fin (k+1)) (u : Fin (j+1)) :
    phase h (index hb 1 (index ha w u)) - phase h (index hb 0 (index ha i u)) =
      delay (duration h j) i w := by
  rw [stamp,stamp,stamp,stamp,total ha]
  have he : (i.rev.val:ℝ)+i.val+1 = (k+1:ℕ) := by
    exact_mod_cast (show i.rev.val+i.val+1 = k+1 by rw [Fin.val_rev];omega)
  unfold Inward.ago delay
  rw [← he]
  simp only [Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one]
  ring

def openCost (L h : ℝ) (y : Space) (F : Leg a → ℝ≥0∞) :=
  ∫⁻ z, bridge L h y z F ∂box L

lemma open_sum {α : Type} (s : Finset α) {f : α → Leg a → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) (L h : ℝ) (y : Space) :
    openCost L h y (fun w => ∑ i ∈ s, f i w) =
      ∑ i ∈ s, openCost L h y (f i) := by
  simp only [openCost,Surfside.bridge_sum _ hf]
  exact lintegral_finsetSum _ fun i _ => Measurable.lintegral_prod_right'
    (show Measurable fun p : Space × Leg a => LoopBounds.arc L h h p.1 p.2 * f i p.2 from
      (measurable_arc _ _ _ measurable_fst measurable_snd).mul ((hf i).comp measurable_snd))

lemma open_mul (hU : U ≠ ∞) (F : Leg a → ℝ≥0∞) (L h : ℝ) (y : Space) :
    openCost L h y (fun w => U * F w) = U * openCost L h y F := by
  simp_rw [openCost,Surfside.bridge_mul hU,lintegral_const_mul' _ _ hU]

lemma open_real (F : Fin n → Leg a → ℝ) (hf : ∀ i, Measurable (F i))
    (hn : ∀ i w, 0 ≤ F i w) (B : Fin n → ℝ) (hb : ∀ i, 0 ≤ B i)
    (he : ∀ i, openCost L h y (fun w => ENNReal.ofReal (F i w)) ≤ ENNReal.ofReal (B i)) :
    openCost L h y (fun w => ENNReal.ofReal (∑ i, F i w)) ≤ ENNReal.ofReal (∑ i, B i) := by
  simp_rw [ENNReal.ofReal_sum_of_nonneg (s:=univ) (f:=fun i => F i _) (fun i _ => hn i _)]
  rw [open_sum _ (f:=fun i w => ENNReal.ofReal (F i w)) (fun i => (hf i).ennreal_ofReal),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hb i)]
  exact sum_le_sum fun i _ => he i

lemma touch (hv : Measurable v) (hg : Guard v C H) (hh : 0 < h)
    (hl : 2*√(duration h a) < L) (y : Space) (l : ℕ)
    (i w : Fin (a+1)) (hi : 0 < phase h w - phase h i) :
    openCost L h y (fun P => potential v L l (P i) (P w)) ≤
      ENNReal.ofReal (C*crest (phase h w - phase h i)) := by
  have he : i.val < w.val := by
    by_contra! ht
    exact (sub_pos.mp hi).not_ge (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hh.le)
  have ht : 0 < 1+(duration h a-(phase h w - phase h i)) :=
    by linarith [Cabin.short_phase hh w,Inward.phase_nn hh i]
  refine (lintegral_mono fun z => Cabin.contact hv hg hh hl y z l i w he).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hL : 0 < L := by linarith [Real.sqrt_nonneg (duration h a)]
  exact (congrArg (_ * ·) (lintegral_hop hL ht y)).trans (mul_one _)

end Bulk.Sound
