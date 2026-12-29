module

public import Bulk.SurfsideTangent

/-! # An extensive conditional contact lower bound with arbitrarily small additive loss -/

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

def slope (v : Space → ℝ≥0∞) (C δ H ε : ℝ) := overhead v C δ / (ε * credit v H)

def fraction (M B : ℝ) := (1+M+1)*B / Real.exp (1+M)

lemma fraction_pos (hM : 0 ≤ M) (hb : 0 < B) : 0 < fraction M B := by
  unfold fraction;positivity

lemma rebate (hM : 0 ≤ M) (hb : 0 < B) (he : 0 < ε) (hs : 0 < s) (_hD : 0 ≤ D)
    (hr : D ≤ M*(ε*B)) (hn : 0 ≤ x) (hl : 0 ≤ t)
    (h₀ : ENNReal.ofReal t * (ENNReal.ofReal (1+M+1) * ENNReal.ofReal (B*s^2)) ≤
      fac (1+M) * (U * ENNReal.ofReal s) + ENNReal.ofReal x * ENNReal.ofReal (D*s^2)) :
    ENNReal.ofReal (fraction M B*s) * ENNReal.ofReal t ≤
      U + ENNReal.ofReal (fraction M B*s) * ENNReal.ofReal (ε*x) := by
  have hc := fraction_pos hM hb
  have hp : 0 < Real.exp (1+M)*s := by positivity
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  rw [mul_add]
  refine le_trans ?_ (h₀.trans (add_le_add ?_ ?_))
  · simp (disch:=positivity) only [← ENNReal.ofReal_mul]
    exact le_of_eq (congrArg ENNReal.ofReal (by unfold fraction;field_simp))
  · rw [ENNReal.ofReal_mul (Real.exp_pos _).le,fac];exact le_of_eq (by ring)
  simp (disch:=positivity) only [← ENNReal.ofReal_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have hh : D ≤ (1+M+1)*(ε*B) := hr.trans (by gcongr;linarith)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (sq_nonneg s)) hn).trans_eq ?_
  unfold fraction;field_simp

def reward (v : Space → ℝ≥0∞) (C δ H ε : ℝ) :=
  fraction (slope v C δ H ε) (credit v H)

lemma reward_pos (hi : 0 < strength v) (hc : 0 < C) (hd : 0 < δ) (H : ℝ) (he : 0 < ε) :
    0 < reward v C δ H ε :=
  fraction_pos (div_nonneg (overhead_pos hi hc hd).le (mul_pos he (credit_pos hi H)).le)
    (credit_pos hi H)

lemma gain (ha : a+1 = 2*(j+1)) (f : Frame v C R L h d b δ j)
    (hi : 0 < strength v) (he : 0 < ε)
    {Y : Paths n a} {S : Finset (Fin n)} {τ : Fin n → Fin n}
    (h₀ : Spaced L b S (fun i => Y i 0))
    (h₁ : Spaced L (2*b) S (fun i => Y (τ i) (pivot ha)))
    (h₂ : Spaced L b S (fun i => Y (π i) 0))
    (hw : ∀ i ∈ S, τ i ≠ i)
    (hr : ∀ i ∈ S, Within L R H (duration h j) (Y i 0) (Y (τ i) (pivot ha)) (Y (π i) 0)) :
    let l := Kernel.cutoff f.good f.box
    let r := reward v C δ H ε * crest (duration h j)
    ENNReal.ofReal r * S.card ≤
      (∑ i ∈ S, expect v L h l π i (mark ha v L l i (τ i)) Y) +
      ENNReal.ofReal r * ENNReal.ofReal (ε*n) := by
  intro l r
  let M := slope v C δ H ε
  have hd := overhead_pos hi f.major.pos f.positive
  have hc := credit_pos hi H
  have hm : 0 < M := div_pos hd (mul_pos he hc)
  have he' : overhead v C δ ≤ M*(ε*credit v H) :=
    le_of_eq (div_mul_cancel₀ _ (mul_pos he hc).ne').symm
  rw [← ENNReal.ofReal_natCast]
  refine rebate hm.le hc he (crest_pos (duration_pos f.step j)) hd.le he'
    (Nat.cast_nonneg n) (Nat.cast_nonneg S.card) ?_
  have hs := sum_le_sum fun i hi => marked ha f π (hw i hi) Y (hr i hi) M
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,← sum_mul] at hs
  rw [ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  refine hs.trans (add_le_add le_rfl ?_)
  refine (sum_le_sum fun i _ => damage_all f.good.measurable f.step L l π i Y
    (probe_meas f.good.measurable _ _ _ _)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun w _ => f.contacts ha h₀ h₁ h₂ (Y w)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end Bulk.Surfside
