module

public import Bulk.BreakersCharged
public import Bulk.BreakersChoose

/-! # A small two-hit error for every separated subfamily -/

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

def loss (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (G : Model (Leg j)) (q : ℕ)
    (π : Perm (Fin n)) (i : Fin n) (Y : Paths n j) :=
  expect v L h l π i (count G q i) Y

lemma limited (fr : Frame v C R L h d b δ j) (hd : 0 < d)
    (hc : turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d))
    (π : Perm (Fin n)) (i : Fin n) (Y : Paths n j) :
    loss v L h (Kernel.cutoff fr.good fr.box) (gas fr.good fr.box fr.step j) q π i Y ≤
      ENNReal.ofReal (2*d*(duration h j*strength v)) :=
  expect_le v fr.box fr.step _ π i Y (count_le fr.good fr.box fr.step hd hc i)
    ENNReal.ofReal_ne_top

lemma good (fr : Frame v C R L h d b δ j) (hd : 0 < d)
    (hc : turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d))
    (hk : critical ≤ d*(√(duration h j))^3)
    (h₀ : Spaced L b J (fun i => Y i 0)) (h₁ : Spaced L b J (fun i => Y (π i) 0))
    (hr : ∀ i ∈ J, torusNorm L (Y (π i) 0 - Y i 0) ≤ H*√(duration h j))
    (hM : 0 < M) (hx : 0 < ξ) (he : 0 < ε)
    (ha : Real.exp (1+M)*(4*ξ+residual C δ ξ d (duration h j) q) + levy C δ ≤
        (1+M+1)*(2*portion H)*ε) :
    let l := Kernel.cutoff fr.good fr.box
    let G := gas fr.good fr.box fr.step j
    ∑ i ∈ J, loss v L h l G q π i Y ≤
      ENNReal.ofReal (ε*n) * ENNReal.ofReal (2*d*(duration h j*strength v)) := by
  intro l G
  have ht := duration_pos fr.step j
  have hs := strength_nn v
  have hh := residual_nn fr.major.pos fr.positive hx hd ht q
  have hp := portion_pos H
  have hb := levy_pos fr.major.pos fr.positive
  refine cancel hM (by positivity) hb.le (by positivity) (crest_pos ht) (by positivity) he ha ?_
  have ht' := sum_le_sum fun i hi => billed fr hd hc π i Y (hr i hi) M
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at ht'
  exact ht'.trans (add_le_add (mul_le_mul_right (summed fr hd hc hk h₀ h₁ hx) _)
    (mul_le_mul_left (exposure_sum fr.good.measurable fr.major fr.step fr.fine
      fr.size fr.radius fr.fits fr.small fr.positive fr.scale h₀ h₁ l) _))

theorem small (hC : 0 < C) (hδ : 0 < δ) (H : ℝ) (he : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {v : Space → ℝ≥0∞} {R L h d b : ℝ} {j n q : ℕ}
      (fr : Frame v C R L h d b δ j), 0 < d →
      turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d) →
      critical ≤ d*(√(duration h j))^3 → q*(d*duration h j) ≤ γ →
      ∀ {Y : Paths n j} {π : Perm (Fin n)} {J : Finset (Fin n)},
      Spaced L b J (fun i => Y i 0) → Spaced L b J (fun i => Y (π i) 0) →
      (∀ i ∈ J, torusNorm L (Y (π i) 0 - Y i 0) ≤ H*√(duration h j)) →
      let l := Kernel.cutoff fr.good fr.box
      let G := gas fr.good fr.box fr.step j
      ∑ i, loss v L h l G q π i Y ≤
        (ENNReal.ofReal (ε*n) + (Jᶜ.card : ℝ≥0∞)) *
          ENNReal.ofReal (2*d*(duration h j*strength v)) := by
  obtain ⟨M,ξ,γ,hm,hx,hg,ha⟩ := choose hC hδ H he
  refine ⟨γ,hg,?_⟩
  intro v R L h d b j n q fr hd hc hk hq Y π J h₀ h₁ hr l G
  rw [← sum_add_sum_compl J,add_mul]
  refine add_le_add (good fr hd hc hk h₀ h₁ hr hm hx he (ha hq)) ?_
  refine (sum_le_sum fun i _ => limited fr hd hc π i Y).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]

end Bulk.Breakers
