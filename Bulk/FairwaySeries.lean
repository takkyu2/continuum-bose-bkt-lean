module

public import Bulk.FairwayNear

/-! # Choosing a return radius before the length of the segment -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fairway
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


open Cove (Vec)
open Deck (Follows flag Front Back)
open Sail (path)
open Canal (chain law)
open Breakers (Z)
open BoseGas2D.Gas (pairSum_comp)
open Classical
variable {G : Model (Leg j)} {r₀ : Perm ι} {i₀ w₀ : ι} {F : Paths k j → Space → ℝ≥0∞}
    {e : Deck.Map (Fin n) (k+1) 1} {hn : n = 1*(k+1+1)+p} {σ : Perm (Back 1 p)}
    {Q : Vec Space (1+p)} {P : Vec Space 1} {D₀ : Space → Space → ℝ≥0∞}

variable {W : Paths (k+1) j → Space → ℝ≥0∞} {D : Paths (1+p) j}
open Anchor (apply₂)

open Inward (duration)
open BoseGas2D.Gas.LoopBounds (blocks blockNext)
open Inlet Cut Unfold

lemma scale_zero : Tendsto (fun H : ℝ => (∑' i, profile H i) / H^3) atTop (𝓝 0) := by
  let F (H : ℝ) (i : ℕ) := profile H i / H^3
  have he (H : ℝ) (hH : 0 < H) (i : ℕ) :
      ‖F H i‖ ≤ 64*Cabin.units * vacuum (i+1) := by
    unfold F
    rw [Real.norm_eq_abs,abs_of_pos (div_pos (profile_pos hH _) (by positivity)),
      div_le_iff₀ (by positivity)]
    exact (min_le_right _ _).trans_eq (by ring)
  have hl (i : ℕ) : Tendsto (fun H => F H i) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (tendsto_const_nhds.div_atTop (tendsto_pow_atTop
        (by decide : (3:ℕ) ≠ 0) (α:=ℝ)) (a:=1)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
      exact div_nonneg (profile_pos hH i).le (by positivity)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  have hs := tendsto_tsum_of_dominated_convergence (vac_summable.mul_left (64*Cabin.units))
    hl ((eventually_gt_atTop (0:ℝ)).mono fun H hH => he H hH)
  simpa only [F,tsum_zero,tsum_div_const] using hs

def weighted (H C t : ℝ) (i : ℕ) :=
  profile H i * Real.exp (min (t*((i+1:ℕ):ℝ)) C)

lemma major (hH : 0 < H) (C t : ℝ) (i : ℕ) :
    ‖weighted H C t i‖ ≤ 64*Cabin.units*H^3 * Real.exp C * vacuum (i+1) := by
  rw [weighted,Real.norm_eq_abs,abs_of_pos (mul_pos (profile_pos hH _) (Real.exp_pos _))]
  refine (mul_le_mul (min_le_right _ _) (Real.exp_le_exp.mpr (min_le_right _ _))
    (Real.exp_pos _).le ((profile_pos hH _).le.trans (min_le_right _ _))).trans_eq ?_
  ring

lemma weight_zero (hH : 0 < H) (hC : 0 ≤ C) :
    Tendsto (fun t => ∑' i, weighted H C t i) (𝓝 0) (𝓝 (∑' i, profile H i)) := by
  apply tendsto_tsum_of_dominated_convergence
    (vac_summable.mul_left (64*Cabin.units*H^3 * Real.exp C)) _
    (Eventually.of_forall (major hH C))
  intro i
  have ht : Continuous (fun t => weighted H C t i) := by unfold weighted;fun_prop
  simpa only [weighted,zero_mul,min_eq_left hC,Real.exp_zero,mul_one] using ht.tendsto 0

theorem radius (he : 0 < ε) (B : ℝ) :
    ∃ H : ℝ, max 1 B ≤ H ∧ ∀ C : ℝ, 0 ≤ C → ∃ δ : ℝ, 0 < δ ∧
      ∀ {t : ℝ} {k : ℕ}, 0 ≤ t → t ≤ δ → t*k ≤ C →
        ∑ i ∈ range k, profile H i * Real.exp (t*((i+1:ℕ):ℝ)) ≤ ε*H^3 := by
  obtain ⟨H,hH,hh⟩ := ((eventually_ge_atTop (max 1 B)).and
    (scale_zero.eventually (gt_mem_nhds he))).exists
  have hp := one_pos.trans_le ((le_max_left _ _).trans hH)
  rw [div_lt_iff₀ (by positivity)] at hh
  refine ⟨H,hH,fun C hC => ?_⟩
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp ((weight_zero hp hC).eventually (gt_mem_nhds hh))
  refine ⟨δ/2,by positivity,fun {t k} ht ht' hc => ?_⟩
  have hs := (vac_summable.mul_left (64*Cabin.units*H^3 * Real.exp C)).of_norm_bounded (major hp C t)
  have hu : (∑' i, weighted H C t i) < ε*H^3 :=
    h (show t ∈ Metric.ball (0:ℝ) δ by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht];linarith)
  refine le_trans ?_ hu.le
  refine le_trans ?_ (hs.sum_le_tsum (range k) (fun i _ => mul_nonneg (profile_pos hp _).le (Real.exp_pos _).le))
  refine le_of_eq (sum_congr rfl fun i hi => ?_)
  rw [weighted,min_eq_left ((mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.succ_le_of_lt (mem_range.mp hi))) ht).trans hc)]

end Bulk.Fairway
