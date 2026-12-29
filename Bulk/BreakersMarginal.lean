module

public import Bulk.BreakersRoot
public import Bulk.SurfsideAverage

/-! # One-point domination for the measure of rooted short cycles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Breakers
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

open Surfside
open Lagoon (turns)
variable {W : (i : ℕ) → Paths (i+1) j → ℝ≥0∞} {f : Leg j → ℝ≥0∞}

lemma one_time (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (i : ℕ)
    (u : Fin (j+1)) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    let G := gas hv hL hh j
    (∫⁻ Z, loop G i Z * 1 * (∑ a, f (Z a u)) ∂Measure.pi fun _ => G.μ) ≤
      hop L ((i+1:ℕ)*duration h j) 0 0 * ∫⁻ y in cell L, f y := by
  intro G
  let F := links G.M (finRotate (i+1))
  have hm : Measurable F := measurable_links G.links _
  have ha (a : Fin (i+1)) : Measurable fun Z => F Z * f (Z a u) :=
    hm.mul (hf.comp ((measurable_pi_apply _).comp (measurable_pi_apply _)))
  have ht (Z : Paths (i+1) j) : loop G i Z * 1 * (∑ a, f (Z a u)) ≤
      ((i+1:ℕ):ℝ≥0∞)⁻¹ * (∑ a, F Z * f (Z a u)) := by
    have hd : Shore.dens G.M G.E (finRotate (i+1)) Z ≤ F Z :=
      mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pairSum_nonneg G.pos _))))
    rw [mul_one,← mul_sum,← mul_assoc]
    exact mul_le_mul_left (mul_le_mul_right hd _) _
  refine (lintegral_mono ht).trans_eq ?_
  erw [lintegral_const_mul _ (measurable_fun_sum _ (fun a _ => ha a)),
    lintegral_finsetSum _ (fun a _ => ha a)]
  have he : j*h+h = duration h j := by unfold duration;push_cast;ring
  have hi (a : Fin (i+1)) : (∫⁻ Z, F Z * f (Z a u) ∂Measure.pi fun _ => G.μ) =
      hop L ((i+1:ℕ)*duration h j) 0 0 * ∫⁻ y in cell L, f y := by
    rw [← he,hop,sub_self]
    exact cycle_mark hL hh (Nat.succ_pos i) a u hf
  simp only [hi,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,ENNReal.inv_mul_cancel (by simp) (by simp),one_mul]

lemma marginal (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h)
    (hc : turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d))
    (u : Fin (j+1)) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ P, f (P u) ∂rooted (gas hv hL hh j) q (fun _ _ => 1)) ≤
      ENNReal.ofReal (2*d) * ∫⁻ y in cell L, f y := by
  rw [formula _ _ (fun _ => measurable_const) (show Measurable fun P : Leg j => f (P u)
    from hf.comp (measurable_pi_apply _))]
  refine le_trans ?_ (mul_le_mul_left hc _)
  rw [turns,sum_mul]
  exact sum_le_sum fun i _ => one_time hv hL hh i u hf

lemma one_probe (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h)
    (hc : turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d))
    (u : Fin (j+1)) (z : Space) (w : Leg j → ℝ) :
    (∫⁻ Q, potential v L (Kernel.cutoff hv hL) z (Q u)
      ∂rooted (gas hv hL hh j) q (paid w)) ≤ ENNReal.ofReal (2*d) * ENNReal.ofReal (strength v) := by
  refine le_trans (lintegral_mono' (mono _ _ (paid_le w)) le_rfl) ?_
  have hf : Measurable (fun y => potential v L (Kernel.cutoff hv hL) z y) :=
    Anchor.apply₂ (potential_meas hv.measurable _ _) measurable_const measurable_id
  refine (marginal hv hL hh hc u hf).trans_eq ?_
  rw [← point_mass hv hL z]
  refine congrArg (_ * ·) (lintegral_congr fun y => ?_)
  rw [pointwise hv hL,pointwise hv hL,← pairValue_neg,neg_sub]

end Bulk.Breakers
