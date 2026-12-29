module

public import Bulk.SurfsideDirect

/-! # Two-sided estimates for paths that make contact at the middle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surfside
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


open Inward (duration phase duration_pos phase_nn phase_le)
open Canal (bridge pinned)
open Function (update)
variable {a₀ i₀ b₀ : Fin n} {P Q : Leg j} {F : Paths n j → ℝ≥0∞}

open Inward (Guard potential potential_meas swap)
open Cabin (cap crest crest_pos short_phase reach portion portion_pos)
open Inshore
variable {S S' : Finset ι} {P₀ P₁ P₂ : ι → Space} {x₀ x₁ x₂ : Space}

open BoseGas2D.Gas.LoopBounds (blocks blockNext)
open BoseGas2D.Gas (lintegral_comp_relabel lintegral_sum_type)

structure Frame (v : Space → ℝ≥0∞) (C R L h d b δ : ℝ) (j : ℕ) : Prop where
  good : IsRepulsive v
  major : Guard v C R
  box : 0 < L
  step : 0 < h
  fine : h ≤ 1/2
  size : 2*√(duration h j) < L
  radius : 0 < b
  fits : b ≤ L
  small : duration h j * d ≤ 1
  positive : 0 < δ
  scale : δ ≤ d*b^3
  room : 2*R ≤ b

lemma Frame.half (f : Frame v C R L h d b δ a) (ha : a+1 = 2*(j+1)) :
    Frame v C R L h d b δ j := by
  have h₁ := f.size
  have h₂ := f.small
  rw [span ha] at h₁ h₂
  refine ⟨f.good,f.major,f.box,f.step,f.fine,?_,f.radius,f.fits,?_,f.positive,f.scale,f.room⟩
  · have ht := duration_pos f.step j
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith : duration h j ≤ 2*duration h j))
      (by norm_num : (0:ℝ) ≤ 2)).trans_lt h₁
  linarith

def credit (v : Space → ℝ≥0∞) (H : ℝ) := strength v * (2*portion H)^2

lemma credit_pos (hi : 0 < strength v) (H : ℝ) : 0 < credit v H := by
  have := portion_pos H;unfold credit;positivity

def Within (L R H t : ℝ) (x z y : Space) :=
  torusNorm L (z-x)+R ≤ H*√t ∧ torusNorm L (z-y)+R ≤ H*√t

lemma near_contact (ha : a+1 = 2*(j+1)) (hv : IsRepulsive v) (hL : 0 < L)
    (hg : Guard v C R) (hh : 0 < h) (he : Within L R H (duration h j) x₀ x₁ x₂) :
    ENNReal.ofReal (credit v H * crest (duration h j)^2) ≤
      bridge L h x₀ x₂ (observe ha v L (Kernel.cutoff hv hL) x₁) := by
  have ht := duration_pos hh j
  have hs := strength_nn v
  have hc := crest_pos ht
  have hp := portion_pos H
  rw [at_middle ha hv.measurable hL hh,credit,mul_assoc,← mul_pow,
    ENNReal.ofReal_mul hs,← point_mass hv hL x₁,← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  by_cases hw : torusNorm L (w-x₁) ≤ R
  · refine mul_le_mul_right ?_ _
    rw [sq,ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (reach hL ht ?_) (reach hL ht ?_)
    · linarith only [he.1,hw,Cabin.triangle L w x₁ x₀]
    rw [Choice.torusNorm_sub_comm]
    linarith only [he.2,hw,Cabin.triangle L w x₁ x₂]
  simp [pointwise hv hL,hg.far _ _ (lt_of_not_ge hw)]

omit [Fintype ι] [DecidableEq ι] in
lemma Frame.toll (f : Frame v C R L h d b δ j) (h₀ : Spaced L b S P₀)
    (h₁ : Spaced L b S P₁) (l : ℕ) (Q : Leg j) :
    ∑ i ∈ S, Surfside.toll v L h l Q (P₀ i) (P₁ i) ≤
      ENNReal.ofReal (levy C δ * crest (duration h j)) := by
  have hC := f.major.pos
  have hm := Porch.total_pos f.positive
  refine (visits f.good.measurable f.major f.step f.fine f.size f.radius f.fits f.small
    f.positive f.scale h₀ h₁ l Q).trans (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Cabin.half_crest (duration_pos f.step j)) hC.le) hm.le) ?_
  unfold levy;exact le_of_eq (by ring)

def overhead (v : Space → ℝ≥0∞) (C δ : ℝ) := strength v * (2*levy C δ)

lemma overhead_pos (hi : 0 < strength v) (hc : 0 < C) (hd : 0 < δ) :
    0 < overhead v C δ := by
  have := levy_pos hc hd;unfold overhead;positivity

omit [Fintype ι] [DecidableEq ι] in
lemma Frame.contacts (ha : a+1 = 2*(j+1)) (f : Frame v C R L h d b δ j)
    (h₀ : Spaced L b S P₀) (h₁ : Spaced L (2*b) S P₁) (h₂ : Spaced L b S P₂) (Q : Leg a) :
    let l := Kernel.cutoff f.good f.box
    (∑ i ∈ S, bridge L h (P₀ i) (P₂ i) (fun P => observe ha v L l (P₁ i) P *
        ENNReal.ofReal (legEnergy v L h l P Q))) ≤
      ENNReal.ofReal (overhead v C δ * crest (duration h j)^2) := by
  intro l
  simp_rw [direct ha f.good.measurable f.box f.step l]
  rw [overhead,mul_assoc,ENNReal.ofReal_mul (strength_nn v)]
  refine average f.good f.box f.major S P₁ (fun i w =>
    Surfside.toll v L h l (blocks ha Q 0) (P₀ i) w * hop L (duration h j) w (P₂ i) +
    hop L (duration h j) (P₀ i) w * Surfside.toll v L h l (blocks ha Q 1) w (P₂ i)) ?_
  intro Z hz
  have h₃ := h₁.move f.room hz
  have ht := duration_pos f.step j
  have hc := crest_pos ht
  have hh := levy_pos f.major.pos f.positive
  have hm := cap f.size ht (le_refl (duration h j))
  refine (sum_le_sum fun i _ => add_le_add (mul_le_mul_right (hm (Z i) (P₂ i)) _)
    (mul_le_mul_left (hm (P₀ i) (Z i)) _)).trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  refine (add_le_add (mul_le_mul_left (f.toll h₀ h₃ l _) _)
    (mul_le_mul_right (f.toll h₃ h₂ l _) _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hc.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end Bulk.Surfside
