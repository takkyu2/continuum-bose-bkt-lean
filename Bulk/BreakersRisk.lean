module

public import Bulk.BreakersMarginal
public import Bulk.BreakersCount
public import Bulk.SurfsideGain

/-! # Disintegrating the two-hit bound over time and over the redrawn leg -/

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

def risk (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (μ : Measure (Leg j)) (P : Leg j) :=
  ∫⁻ Q, ENNReal.ofReal (legEnergy v L h l P Q) ∂μ

def rate (v : Space → ℝ≥0∞) (L : ℝ) (l : ℕ) (μ : Measure (Leg j)) (u : Fin (j+1)) (P : Leg j) :=
  ∫⁻ Q, potential v L l (P u) (Q u) ∂μ

variable {μ ν : Measure (Leg j)}

lemma double (hv : Measurable v) (L : ℝ) (l : ℕ) (u : Fin (j+1)) :
    Measurable fun t : Leg j × Leg j => potential v L l (t.1 u) (t.2 u) :=
  Anchor.apply₂ (potential_meas hv L l) (by fun_prop) (by fun_prop)

lemma rate_meas [SFinite μ] (hv : Measurable v) (L : ℝ) (l : ℕ) (u : Fin (j+1)) :
    Measurable (rate v L l μ u) :=
  (double hv L l u).lintegral_prod_right'

lemma risk_eq (hv : Measurable v) (L : ℝ) (hh : 0 < h) (l : ℕ) (μ : Measure (Leg j)) (P : Leg j) :
    risk v L h l μ P = ∑ u, ENNReal.ofReal h * rate v L l μ u P := by
  simp_rw [risk,Surfside.energy v L hh l P]
  have hf (u : Fin (j+1)) :
      Measurable fun Q : Leg j => ENNReal.ofReal h * potential v L l (P u) (Q u) :=
    measurable_const.mul ((double hv L l u).comp (f:=fun Q : Leg j => (P,Q)) (measurable_const.prodMk measurable_id))
  rw [lintegral_finsetSum _ (fun u _ => hf u)]
  exact sum_congr rfl fun _ _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

lemma short_bound (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (hd : 0 < d)
    (hc : turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d)) (w : Leg j → ℝ) (P : Leg j) :
    risk v L h (Kernel.cutoff hv hL) (rooted (gas hv hL hh j) q (paid w)) P ≤
      ENNReal.ofReal (2*d*(duration h j*strength v)) := by
  rw [risk_eq hv.measurable L hh]
  refine (sum_le_sum fun u _ => mul_le_mul_right (one_probe hv hL hh hc u (P u) w) _).trans_eq ?_
  have hi := strength_nn v
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast]
  simp (disch:=positivity) only [← ENNReal.ofReal_mul]
  exact congrArg ENNReal.ofReal (by unfold duration;ring)

lemma count_le (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (hd : 0 < d)
    (hc : turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d)) (i : Fin n) (Y : Paths n j) :
    count (gas hv hL hh j) q i Y ≤ ENNReal.ofReal (2*d*(duration h j*strength v)) :=
  short_bound hv hL hh hd hc (off _ i Y) (Y i)

lemma free [SFinite μ] (hv : Measurable v) (L : ℝ) (hh : 0 < h) (l : ℕ) (x y : Space) :
    bridge L h x y (risk v L h l μ) =
      ∑ u, ENNReal.ofReal h * bridge L h x y (rate v L l μ u) := by
  have he : risk v L h l μ = fun P => ∑ u, ENNReal.ofReal h * rate v L l μ u P :=
    funext (risk_eq hv L hh l μ)
  rw [he,bridge_sum _ (f:=fun u P => ENNReal.ofReal h * rate v L l μ u P)
    (fun u => measurable_const.mul (rate_meas hv L l u))]
  exact sum_congr rfl fun _ _ => bridge_mul ENNReal.ofReal_ne_top _ _ _ _ _

lemma swap_rate [SFinite μ] (hv : Measurable v) (L h : ℝ) (l : ℕ) (x y : Space) (u : Fin (j+1)) :
    bridge L h x y (rate v L l μ u) =
      ∫⁻ Q, bridge L h x y (fun P => potential v L l (P u) (Q u)) ∂μ := by
  have hm (P : Leg j) : Measurable fun Q : Leg j => potential v L l (P u) (Q u) :=
    (double hv L l u).comp (f:=fun Q : Leg j => (P,Q)) (measurable_const.prodMk measurable_id)
  have hf : Measurable (fun t : Leg j × Leg j => LoopBounds.arc L h h y t.1 *
      potential v L l (t.1 u) (t.2 u)) :=
    ((arc_meas L h y j).comp measurable_fst).mul (double hv L l u)
  refine Eq.trans ?_ (lintegral_lintegral_swap (μ:=pinned x L j) (ν:=μ)
    (f:=fun P Q => LoopBounds.arc L h h y P * potential v L l (P u) (Q u)) hf.aemeasurable)
  unfold bridge
  refine lintegral_congr fun P => ?_
  exact (lintegral_const_mul (μ:=μ) (LoopBounds.arc L h h y P) (hm P)).symm

end Bulk.Breakers
