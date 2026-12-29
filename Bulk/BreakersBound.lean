module

public import Bulk.BreakersFree
public import Bulk.BreakersTime

/-! # Integrated error bound on separated free bridges -/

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

variable {J : Finset (Fin n)} {μ : Measure (Leg j)} {ξ γ : ℝ}

def residual (C δ ξ d β : ℝ) (q : ℕ) := width C δ ξ * (q*(d*β))

lemma residual_nn (hc : 0 < C) (hδ : 0 < δ) (hx : 0 < ξ) (hd : 0 < d) (ht : 0 < β) (q : ℕ) :
    0 ≤ residual C δ ξ d β q := by
  have := width_pos hc hδ hx;unfold residual;positivity

lemma phase_bound (fr : Frame v C R L h d b δ j) (hd : 0 < d)
    (hc : turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d))
    (hk : critical ≤ d*(√(duration h j))^3)
    (h₀ : Spaced L b J (fun i => Y i 0)) (h₁ : Spaced L b J (fun i => Y (π i) 0))
    (hx : 0 < ξ) (w : Fin (j+1)) :
    let l := Kernel.cutoff fr.good fr.box
    let G := gas fr.good fr.box fr.step j
    (∑ i ∈ J, bridge L h (Y i 0) (Y (π i) 0) (rate v L l (law G q Y i) w)) ≤
      ENNReal.ofReal (toll h ξ (residual C δ ξ d (duration h j) q) w *
        (n*(crest (duration h j)*(2*d*strength v)))) := by
  intro l G
  have ht := duration_pos fr.step j
  have hh := crest_pos ht
  have hf := crest_pos (half_pos ht)
  have hi := strength_nn v
  have hC := fr.major.pos
  have ha := residual_nn hC fr.positive hx hd ht q
  by_cases he : ξ*√(duration h j) ≤ √(1+gap h w)
  · have hb := Porch.limit_nn b (gap h w) fr.radius
    refine (inner fr hd hc h₀ h₁ w).trans ?_
    rw [← ENNReal.ofReal_natCast]
    simp (disch:=positivity) only [← ENNReal.ofReal_mul]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (show 0 ≤ ξ*√(duration h j)*Inward.root (gap h w) from
        mul_nonneg (by positivity) (Inward.root_pos (gap_nn fr.step w)).le))
        (by positivity : 0 ≤ n*(crest (duration h j)*(2*d*strength v))))
    refine (mul_le_mul_of_nonneg_right
      (wide hd fr.radius ht hC fr.positive hx fr.scale hk he) (by positivity)).trans_eq ?_
    unfold residual;ring
  refine (edge fr hc Y π J w).trans ?_
  rw [← ENNReal.ofReal_natCast]
  simp (disch:=positivity) only [← ENNReal.ofReal_mul]
  exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (by positivity)
    (early fr.step ha (lt_of_not_ge he)))

lemma summed (fr : Frame v C R L h d b δ j) (hd : 0 < d)
    (hc : turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d))
    (hk : critical ≤ d*(√(duration h j))^3)
    (h₀ : Spaced L b J (fun i => Y i 0)) (h₁ : Spaced L b J (fun i => Y (π i) 0))
    (hx : 0 < ξ) :
    let l := Kernel.cutoff fr.good fr.box
    let G := gas fr.good fr.box fr.step j
    let β := duration h j
    (∑ i ∈ J, bridge L h (Y i 0) (Y (π i) 0) (risk v L h l (law G q Y i))) ≤
      ENNReal.ofReal ((4*ξ+residual C δ ξ d β q) * (n*(crest β*(2*d*(β*strength v))))) := by
  intro l G β
  let B := residual C δ ξ d β q
  have ht : 0 < β := duration_pos fr.step j
  have ht' := duration_pos fr.step j
  have hh := crest_pos ht'
  have hi := strength_nn v
  have ha : 0 ≤ B := residual_nn fr.major.pos fr.positive hx hd ht q
  have hq := fr.step
  let E := n*(crest (duration h j)*(2*d*strength v))
  have he : 0 ≤ E := by unfold E;positivity
  simp_rw [free fr.good.measurable L fr.step l]
  rw [sum_comm]
  simp_rw [← mul_sum]
  refine (mul_le_mul_right (sum_le_sum fun w _ => phase_bound fr hd hc hk h₀ h₁ hx w) _).trans ?_
  change ENNReal.ofReal h * (∑ w : Fin (j+1), ENNReal.ofReal (toll h ξ B w * E)) ≤ _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => mul_nonneg (toll_nn hq hx ha w) he),
    ← sum_mul,← ENNReal.ofReal_mul hq.le,← mul_assoc]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
    (toll_sum hq fr.fine hx B j) he).trans_eq ?_)
  unfold E B β;ring

end Bulk.Breakers
