module

public import Bulk.GulfOutput

/-! # Sufficient conditions for small total self and external costs -/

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

open Brook (zed)
open Sound (seamRate)
variable {c₀ z₀ w₀ τ η₀ : ℝ}

def distant (R β I e M : ℝ) (k : ℕ) :=
  (64*R^3) * (k^2*β*I) * (e^2*M^11)

structure Small (C H R s β I e M B : ℝ) (k m : ℕ) : Prop where
  rad : 0 < R
  room : H ≤ R/4
  inside : s ≤ R/4
  height : 0 < e
  constant : 1 ≤ M
  near : (64*R^3)*seamRate C β k*(e*M^11) ≤ 1/2
  far : m*distant R β I e M k ≤ 1
  outside : k*(β*I)*(e*M^11) ≤ B

lemma Small.pos (hs : Small C H R s β I e M B k m) : 0 < M := lt_of_lt_of_le one_pos hs.constant

lemma same (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (hg : Guard v C H)
    (hs : Small C H R s (duration h j) (strength v) e M B (k+1) (n+1))
    (hl : 2*√(2*((k+1:ℕ):ℝ)*duration h j) < L) (hr : 6 ≤ r) (hn : n+1 = 2*r)
    (hu : Mooring.Control (ref hv hL hh j q k R s o).mat (ENNReal.ofReal M) (ENNReal.ofReal e)) :
    let G := gas hv hL hh j
    let A := ref hv hL hh j q k R s o
    (∫⁻ X, A.law (n+1) X * ENNReal.ofReal (pairSum (cross G) X)
      ∂Measure.pi fun _ => base L (k+1) j) ≤ zed A.mat r * ENNReal.ofReal (n+1:ℕ) := by
  intro G A
  have hM := hs.pos
  have he := hs.height
  have hR := hs.rad
  have hI := strength_nn v
  have ht := duration_pos hh j
  let t := distant R (duration h j) (strength v) e M (k+1)
  have hx : 0 ≤ t := by unfold t distant;positivity
  refine (A.pairs hu hr hn (Sound.cross_meas G _ _) (Sound.cross_sym G)
    (Sound.cross_nn G) (show (0:ℝ) ≤ 1/2 by norm_num) hx ?_ ?_).trans ?_
  · refine (mul_le_mul_left (Sound.adjacent (hm:=Strait.paid_meas ..) (o:=o)
      (s:=s) hv hg hL hh hR hl (Strait.paid_le _ q _)) _).trans ?_
    have hc := Sound.seam_pos hg.pos ht (Nat.succ_pos k)
    rw [size,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_pow hM.le,
      ← ENNReal.ofReal_mul he.le,← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hs.near
  · refine (mul_le_mul_left (Sound.distant (hm:=Strait.paid_meas ..) (o:=o)
      hv hg hL hh hR hs.room hs.inside (Strait.paid_le _ q _)) _).trans_eq ?_
    rw [size,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_pow hM.le,
      ← ENNReal.ofReal_pow he.le,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    rfl
  · have hu' : (n+1:ℕ)*t ≤ 1 := hs.far
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    nlinarith [mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α:=ℝ) (n+1))]

lemma other (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (hg : Guard v C H)
    (hs : Small C H R s (duration h j) (strength v) e M B (k+1) (n+1))
    (hr : 6 ≤ r) (hn : n+1 = 2*r)
    (hu : Mooring.Control (ref hv hL hh j q k R s o).mat (ENNReal.ofReal M) (ENNReal.ofReal e))
    (Y : Paths p j) :
    let G := gas hv hL hh j
    let A := ref hv hL hh j q k R s o
    (∫⁻ X, A.law (n+1) X * ENNReal.ofReal (∑ i, cross G (X i) Y)
      ∂Measure.pi fun _ => base L (k+1) j) ≤
      zed A.mat r * ((n+1:ℕ)*ENNReal.ofReal (B*amt (fraction L R o) Y)) := by
  intro G A
  have hM := hs.pos
  have he := hs.height
  have hI := strength_nn v
  have ht := duration_pos hh j
  refine A.external hu hr hn (P:=fun X => cross G X Y)
    (apply₂ (Sound.cross_meas _ _ _) measurable_id measurable_const) (fun _ => Sound.cross_nn ..) ?_
  refine (mul_le_mul_left (Sound.fixed (hm:=Strait.paid_meas ..) (o:=o)
    hv hg hL hh hs.room hs.inside (Strait.paid_le _ q _) Y) _).trans ?_
  have hp : 0 ≤ ∑ i, fraction L R o (Y i) := sum_nonneg fun i _ => Sound.fraction_nn ..
  rw [← ENNReal.ofReal_pow hM.le,← ENNReal.ofReal_mul he.le,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  exact le_trans (le_of_eq (by unfold amt;ring)) (mul_le_mul_of_nonneg_right hs.outside hp)

end Bulk.Gulf
