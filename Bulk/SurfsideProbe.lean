module

public import Bulk.InshoreConserve
public import Bulk.PorchPrice

/-! # Summable exposure of bridges with separated ends -/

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

def Spaced (L b : ℝ) (S : Finset ι) (P : ι → Space) :=
  ∀ i ∈ S, ∀ w ∈ S, i ≠ w → b ≤ torusNorm L (P i-P w)

omit [DecidableEq ι] [Fintype ι] in
lemma Spaced.mono (hs : Spaced L b S P₀) (ht : S' ⊆ S) : Spaced L b S' P₀ :=
  fun i hi w hw => hs i (ht hi) w (ht hw)

omit [DecidableEq ι] [Fintype ι] in
lemma Spaced.point (hs : Spaced L b S P₀) (hb : 0 < b) (hl : b ≤ L)
    (ht : 0 ≤ t) (hu : 1+t ≤ u) (z : Space) :
    ∑ i ∈ S, hop L u (P₀ i) z ≤ ENNReal.ofReal (Porch.limit b t) := by
  let a := min (b/4) (√(1+t))
  have ha : 0 < a := by unfold a;positivity
  have h₁ : 2*a < b := by linarith [show a ≤ b/4 from min_le_left ..]
  refine (Inward.sum_heat (h₁.trans_le hl) (show 0 < u by linarith) ha
    ((min_le_right ..).trans (Real.sqrt_le_sqrt hu)) P₀ S
    (fun i hi w hw h => h₁.trans_le (hs i hi w hw h)) z).trans (ENNReal.ofReal_le_ofReal ?_)
  have hk := Packing.K_pos
  unfold a Porch.limit Inward.envelope
  rw [div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ hk.le
  rcases le_total (b/4) (√(1+t)) with h|h
  · rw [min_eq_left h,show 1/(b/4)^3 = 64/b^3 by ring]
    exact le_add_of_nonneg_left (by positivity)
  rw [min_eq_right h]
  exact le_add_of_nonneg_right (by positivity)

def gap (h : ℝ) (w : Fin (j+1)) := min (phase h w) (duration h j - phase h w)

lemma gap_nn (hh : 0 < h) (w : Fin (j+1)) : 0 ≤ gap h w :=
  le_min (phase_nn hh w) (sub_nonneg.mpr (phase_le hh w))

lemma sum_limit (hh : 0 < h) (hf : h ≤ 1/2) (hb : 0 < b)
    (ht : duration h j * d ≤ 1) (hδ : 0 < δ) (he : δ ≤ d*b^3) :
    (∑ w : Fin (j+1), h * Porch.limit b (gap h w)) ≤ Porch.total δ := by
  have hm := Porch.price_le (n:=1) hh hf hb (by rw [Nat.cast_one,one_mul];exact ht) hδ he
  simpa [Porch.price,Inward.age,Inward.ago,Inward.left,gap] using hm

def closer (h : ℝ) (w : Fin (j+1)) (x y : Space) :=
  if phase h w ≤ duration h j-phase h w then x else y

lemma probe (hg : Guard v C R) (hh : 0 < h)
    (hL : 2*√(duration h j) < L) (x y z : Space) (l : ℕ) (w : Fin (j+1)) :
    bridge L h x y (fun P => potential v L l (P w) z) ≤
      ENNReal.ofReal (C*crest (duration h j/2)) * hop L (gap h w+1) (closer h w x y) z := by
  have ht := duration_pos hh j
  have hl : 0 < L := lt_of_le_of_lt (by positivity) hL
  have hm : 2 * √(duration h j/2) < L :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith : duration h j/2 ≤ duration h j))
      (by norm_num : (0:ℝ) ≤ 2)).trans_lt hL
  have hc := Cabin.both hl hh (by positivity) hm le_rfl w x y one_pos z
  rw [ENNReal.ofReal_mul hg.pos.le,mul_assoc]
  refine le_trans ?_ (mul_le_mul_right hc _)
  rw [bridge,bridge,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun P => ?_
  rw [mul_left_comm (ENNReal.ofReal C)]
  exact mul_le_mul_right (hg.bound _ _ _ _) _

omit [DecidableEq ι] [Fintype ι] in
lemma many (hg : Guard v C R) (hh : 0 < h) (hb : 0 < b)
    (hL : 2*√(duration h j) < L) (hl : b ≤ L) (h₀ : Spaced L b S P₀)
    (h₁ : Spaced L b S P₁) (z : Space) (l : ℕ) (w : Fin (j+1)) :
    (∑ i ∈ S, bridge L h (P₀ i) (P₁ i) (fun P => potential v L l (P w) z)) ≤
      ENNReal.ofReal (C*crest (duration h j/2)) * ENNReal.ofReal (Porch.limit b (gap h w)) := by
  refine (sum_le_sum fun i _ => probe hg hh hL (P₀ i) (P₁ i) z l w).trans ?_
  rw [← mul_sum]
  have hc : Spaced L b S (fun i => closer h w (P₀ i) (P₁ i)) := by
    unfold closer
    split <;> assumption
  exact mul_le_mul_right (hc.point hb hl (gap_nn hh w) (add_comm ..).le z) _

end Bulk.Surfside
