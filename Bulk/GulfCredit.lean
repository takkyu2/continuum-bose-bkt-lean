module

public import Bulk.GulfSmall
public import Bulk.BrookTangent

/-! # Linear lower bound for a marked addition -/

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

def Credit (G : Model (Leg j)) (q l : ℕ) (x τ B : ℝ) (f : Leg j → ℝ) :=
  ∀ {p : ℕ} (Y : Paths p j), 1 ≤ ENNReal.ofReal (B*amt f Y) +
    ENNReal.ofReal B * fac (τ*(l+1:ℕ)) * output G q l x f Y

lemma transfer {Z W A : ℝ≥0∞} (hZ : Z ≠ 0) (hZ' : Z ≠ ∞)
    (hc : fac (3*(n+1:ℕ)) ≤ A*Z)
    (he : Z * (n+1:ℕ) ≤ Z*((n+1:ℕ)*V) + fac (3*(n+1:ℕ))*W) :
    1 ≤ V + A * W := by
  have hf : Z * (n+1:ℕ) ≠ ∞ := ENNReal.mul_ne_top hZ' (by simp)
  have hz : Z * (n+1:ℕ) ≠ 0 := mul_ne_zero hZ (by simp)
  apply (ENNReal.mul_le_mul_iff_right hz hf).mp
  rw [mul_one,mul_add,mul_assoc Z _ V]
  refine he.trans (add_le_add le_rfl ?_)
  have hn : (1:ℝ≥0∞) ≤ (n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
  exact (mul_le_mul_left (hc.trans (mul_le_mul_right (le_mul_of_one_le_right' hn) _)) _).trans_eq
    (by ring)

theorem insertion (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (hd : 0 < d)
    (hc : Lagoon.turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d))
    (hg : Guard v C H) (hs : Small C H R s (duration h j) (strength v) e M B (k+1) (n+1))
    (hl : 2*√(2*((k+1:ℕ):ℝ)*duration h j) < L) (hr : 6 ≤ r) (hn : n+1 = 2*r)
    (hu : Mooring.Control (ref hv hL hh j q k R s o).mat (ENNReal.ofReal M) (ENNReal.ofReal e))
    (hk : l+1 = (n+1)*(k+1)) (hx : 0 ≤ x)
    (he : (Real.exp x-1)*((k+1:ℕ)*(2*d*(duration h j*strength v))) ≤ 1)
    (hz : fac (3*(n+1:ℕ)) ≤ ENNReal.ofReal B * fac (τ*(l+1:ℕ)) *
      zed (ref hv hL hh j q k R s o).mat r) :
    Credit (gas hv hL hh j) q l x τ B (fraction L R o) := by
  intro p Y
  let G := gas hv hL hh j
  let A := ref hv hL hh j q k R s o
  have hf := hu.budget.fin r (by omega)
  have hz' : zed A.mat r ≠ 0 := by
    intro hzero
    change _ ≤ _ * zed A.mat r at hz
    rw [hzero,mul_zero] at hz
    exact (fac_pos _).not_ge hz
  refine transfer hz' hf hz ?_
  have hm := A.mass hn (by omega)
  have he₁ := same hv hL hh hg hs hl hr hn hu
  have he₂ := other hv hL hh hg hs hr hn hu Y
  have ht := complete hv hL hh hd hc hs.rad hs.inside hk (o:=o) Y hx he
  have he' := Brook.linear_lower (ν:=Measure.pi fun _ => base L (k+1) j)
    (E:=pairSum (cross G)) (F:=fun X => ∑ i, cross G (X i) Y)
    (Nat.cast_nonneg (α:=ℝ) (n+1)) (A.law_meas (n+1))
    (BoseGas2D.Gas.measurable_pairSum (Sound.cross_meas _ _ _))
    (measurable_fun_sum _ fun i _ => apply₂ (Sound.cross_meas _ _ _)
      (measurable_pi_apply i) measurable_const)
    (pairSum_nonneg (Sound.cross_nn _)) (by rw [hm];exact hf)
    (by rw [hm];exact he₁)
  rw [hm,ENNReal.ofReal_natCast] at he'
  refine he'.trans (add_le_add he₂ ?_)
  refine (mul_le_mul_right ht _).trans_eq ?_
  rw [← mul_assoc]
  change fac _ * fac _ * _ = _
  rw [fac_mul,show 2*((n+1:ℕ):ℝ)+(n+1:ℕ) = 3*(n+1:ℕ) by ring]

end Bulk.Gulf
