module

public import Bulk.InshoreCost
public import Bulk.SurfsideExposure

/-! # Measure of short cycles rooted at a leg, with an arbitrary nonnegative test -/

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

def rooted (G : Model (Leg j)) (q : ℕ) (W : (i : ℕ) → Paths (i+1) j → ℝ≥0∞) : Measure (Leg j) :=
  Measure.sum fun i : Fin q => Measure.sum fun a : Fin (i.val+1) =>
    Measure.map (fun Z => Z a)
      ((Measure.pi fun _ => G.μ).withDensity (fun Z => loop G i.val Z * W i.val Z))

instance (G : Model (Leg j)) (q : ℕ) (W : (i : ℕ) → Paths (i+1) j → ℝ≥0∞) :
    SFinite (rooted G q W) := by unfold rooted;infer_instance

lemma formula (G : Model (Leg j)) (q : ℕ) (hw : ∀ i, Measurable (W i)) (hf : Measurable f) :
    (∫⁻ P, f P ∂rooted G q W) =
      ∑ i ∈ range q, ∫⁻ Z, loop G i Z * W i Z * (∑ a, f (Z a)) ∂Measure.pi fun _ => G.μ := by
  rw [rooted,lintegral_sum_measure,tsum_fintype,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  have hm (a : Fin (i.val+1)) := ((loop_meas G i.val).mul (hw _)).mul (hf.comp (measurable_pi_apply a))
  rw [lintegral_sum_measure,tsum_fintype]
  simp only [mul_sum]
  erw [lintegral_finsetSum _ (fun a _ => hm a)]
  refine sum_congr rfl fun a _ => ?_
  rw [lintegral_map hf (measurable_pi_apply a)]
  exact lintegral_withDensity_eq_lintegral_mul _ ((loop_meas G _).mul (hw _))
    (hf.comp (measurable_pi_apply _))

lemma mono (G : Model (Leg j)) (q : ℕ) {W' : (i : ℕ) → Paths (i+1) j → ℝ≥0∞}
    (hw : ∀ i, W i ≤ W' i) : rooted G q W ≤ rooted G q W' := by
  refine Measure.le_iff.mpr ?_
  intro s hs
  rw [rooted,rooted,Measure.sum_apply _ hs,Measure.sum_apply _ hs]
  refine tsum_le_tsum fun i => ?_
  rw [Measure.sum_apply _ hs,Measure.sum_apply _ hs]
  refine tsum_le_tsum fun a => ?_
  rw [Measure.map_apply (measurable_pi_apply a) hs,Measure.map_apply (measurable_pi_apply a) hs,
    withDensity_apply _ ((measurable_pi_apply a) hs),withDensity_apply _ ((measurable_pi_apply a) hs)]
  exact lintegral_mono fun Z => mul_le_mul_right (hw _ Z) _

def paid (g : Leg j → ℝ) (i : ℕ) (Z : Paths (i+1) j) := hit g Z

lemma paid_meas (hg : Measurable g) (i : ℕ) : Measurable (paid g i) := hit_meas hg _

lemma paid_le (g : Leg j → ℝ) (i : ℕ) : paid g i ≤ (fun _ => 1) := fun _ => hit_le _ _

lemma paid_mono (he : g ≤ w) (i : ℕ) : paid g i ≤ paid w i := by
  intro Z
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg
    (sum_le_sum fun a _ => he (Z a)))) _)

lemma mass (G : Model (Leg j)) (q : ℕ) (hg : Measurable g) :
    rooted G q (paid g) Set.univ ≤ q * price G q g 0 := by
  rw [← lintegral_one,formula G q (paid_meas hg) measurable_const,Littoral.price,mul_sum]
  refine sum_le_sum fun i hi => ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Littoral.cost,
    show ∀ Z : Paths (i+1) j, amt (0 : Leg j → ℝ) Z = 0 by simp [amt],neg_zero,fac_zero]
  rw [lintegral_mul_const' _ _ (ENNReal.natCast_ne_top (i+1)),mul_comm]
  exact mul_le_mul_left (Nat.cast_le.mpr (Nat.succ_le_of_lt (mem_range.mp hi))) _

end Bulk.Breakers
