module

public import Bulk.SoundFree

/-! # Testing the position of a single bead against an exterior leg -/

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

lemma bead (hL : 0 < L) (hh : 0 < h) (hw : ∀ X y, W X y ≤ 1)
    (i : Fin (k+1)) (u : Fin (j+1)) (hf : Measurable f) :
    (∫⁻ X, (localSource L h R s o W hm).weightSum X * f (X i u) ∂base L (k+1) j) ≤
      ∫⁻ w, f w ∂box L := by
  let b := Cabin.index (width k j) i u
  have he := integrate_arc L h (F:=fun w => f (w b)) (by fun_prop)
    (g':=fun _ => 1) measurable_const
  simp only [mul_one,arc_one hL hh b hf] at he
  rw [flatten (width k j)]
  refine le_trans ?_ he.le
  refine lintegral_mono fun w => ?_
  rw [ChannelLoop.Source.weightSum,← lintegral_mul_const _ (ChannelLoop.Source.meas _ _)]
  refine lintegral_mono fun z => mul_le_mul' ((free_bound hw _ _).trans_eq
    (Canal.arc_blocks _ _ _ _ _)) le_rfl

lemma within (hs : s ≤ R/4) {X : Paths (k+1) j} (hz : gate L R s o W X y ≠ 0)
    (i : Fin (k+1)) (u : Fin (j+1)) : Inside L (3*R/4) o (X i u) := by
  have hy : Inside L (R/2) o (X 0 0) := by
    by_contra he;exact hz (by simp [gate,door,disk,he])
  have ht : torusNorm L (X i u-X 0 0) ≤ s := by
    by_contra! he
    have hf : Canal.Escapes L s X y := Or.inl ⟨_,_,he⟩
    exact hz (by simp [gate,Fjord.calm,hf])
  have he := Survive.torusNorm_add_le L (X i u-X 0 0) (X 0 0-o)
  rw [sub_add_sub_cancel] at he
  unfold Inside at *
  linarith

lemma outside (hg : Guard v C H) (hr : H ≤ R/4) (hs : s ≤ R/4) (i : Fin (k+1))
    (u : Fin (j+1)) (he : ¬ Inside L R o y) (X : Paths (k+1) j) :
    (localSource L h R s o W hm).weightSum X * pairValue v L (X i u-y) = 0 := by
  by_cases ha : ∃ z, gate L R s o W X z ≠ 0
  · obtain ⟨z,hz⟩ := ha
    have hl := within hs hz i u
    have ht := Survive.torusNorm_add_le L (y-X i u) (X i u-o)
    rw [sub_add_sub_cancel,← neg_sub (X i u) y,Choice.torusNorm_neg] at ht
    unfold Inside at *
    rw [hg.far _ _ (by linarith),mul_zero]
  push Not at ha
  have he (z : Space) : (localSource L h R s o W hm).wt X z = 0 := by
    change chain _ z X * gate L R s o W X z = 0
    rw [ha,mul_zero]
  simp [ChannelLoop.Source.weightSum,he]

def indicator (L R : ℝ) (o y : Space) : ℝ := if Inside L R o y then 1 else 0

def fraction (L R : ℝ) (o : Space) (P : Leg j) :=
  (∑ u, indicator L R o (P u)) / (j+1:ℕ)

lemma ind_nn (L R : ℝ) (o y : Space) : 0 ≤ indicator L R o y := by
  unfold indicator;split <;> simp

lemma fraction_nn (L R : ℝ) (o : Space) (P : Leg j) : 0 ≤ fraction L R o P :=
  div_nonneg (sum_nonneg fun _ _ => ind_nn ..) (by positivity)

lemma bead_pair (hv : IsRepulsive v) (hg : Guard v C H) (hL : 0 < L) (hh : 0 < h)
    (hr : H ≤ R/4) (hs : s ≤ R/4) (hw : ∀ X y, W X y ≤ 1)
    (i : Fin (k+1)) (u : Fin (j+1)) (y : Space) :
    (∫⁻ X, (localSource L h R s o W hm).weightSum X * pairValue v L (X i u-y)
        ∂base L (k+1) j) ≤ ENNReal.ofReal (strength v) * ENNReal.ofReal (indicator L R o y) := by
  by_cases he : Inside L R o y
  · simp only [indicator,ite_eq_left he,ENNReal.ofReal_one,mul_one]
    exact (bead hL hh hw i u (f:=fun z => pairValue v L (z-y))
      ((measurable_pairValue hv.measurable L).comp (by fun_prop))).trans_eq (pair_integral hv hL _)
  simp [outside (hm:=hm) (h:=h) hg hr hs i u he]

end Bulk.Sound
