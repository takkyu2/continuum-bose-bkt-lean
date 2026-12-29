module

public import Bulk.BreakersSmall
public import Bulk.PorchSlice

/-! # Summing expectations against the original interacting mesh -/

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

def Z (G : Model (Leg j)) (n : ℕ) := part G n (fun _ _ => 1)

lemma constant (G : Model (Leg j)) (n : ℕ) (hu : U ≠ ∞) :
    part G n (fun _ _ => U) = U * Z G n := by
  simp only [Z,part_mul G n _ hu,mul_one]

lemma replace (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h)
    (i : Fin n) {F : Perm (Fin n) → Paths n j → ℝ≥0∞} (hf : ∀ π, Measurable (F π)) :
    let G := gas hv hL hh j
    part G n (fun π => expect v L h (Kernel.cutoff hv hL) π i (F π)) =
      part G n F := by
  intro G
  exact congrArg (_ * ·) (sum_congr rfl fun π _ =>
    Inshore.preserve hv.measurable hL hh (Kernel.cutoff hv hL) π i (hf π))

def total (G : Model (Leg j)) (q : ℕ) (Y : Paths n j) := ∑ i, count G q i Y

lemma total_meas (G : Model (Leg j)) (q n : ℕ) : Measurable (total G q (n:=n)) :=
  measurable_fun_sum _ fun _ _ => count_meas _ _ _

lemma original (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (q n j : ℕ) :
    let G := gas hv hL hh j
    let l := Kernel.cutoff hv hL
    part G n (fun _ => total G q) = part G n (fun π Y => ∑ i, loss v L h l G q π i Y) := by
  intro G l
  have hm (i : Fin n) (π : Perm (Fin n)) : Measurable (loss v L h l G q π i) :=
    expect_meas hv.measurable _ _ _ _ _ (count_meas _ _ _)
  unfold total
  rw [← part_sum G n (fun i _ => count G q i) univ (fun i _ _ => count_meas _ _ _),
    ← part_sum G n (fun i π => loss v L h l G q π i) univ (fun i _ => hm i)]
  exact sum_congr rfl fun i _ =>
    (replace hv hL hh i (F:=fun _ => count G q i) (fun _ => count_meas _ _ _)).symm

theorem estimate (hC : 0 < C) (hδ : 0 < δ) (H : ℝ) (he : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {v : Space → ℝ≥0∞} {R L h d b : ℝ} {j n q : ℕ}
      (fr : Frame v C R L h d b δ j), 0 < d →
      turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d) →
      critical ≤ d*(√(duration h j))^3 → q*(d*duration h j) ≤ γ →
      ∀ {F : Perm (Fin n) → Paths n j → ℝ≥0∞},
      (∀ (π : Perm (Fin n)) Y, ∃ J : Finset (Fin n),
        Spaced L b J (fun i => Y i 0) ∧ Spaced L b J (fun i => Y (π i) 0) ∧
        (∀ i ∈ J, torusNorm L (Y (π i) 0 - Y i 0) ≤ H*√(duration h j)) ∧
        (Jᶜ.card:ℝ≥0∞) ≤ F π Y) →
      let G := gas fr.good fr.box fr.step j
      part G n (fun _ => total G q) ≤ ENNReal.ofReal (2*d*(duration h j*strength v)) *
        (ENNReal.ofReal (ε*n) * Z G n + part G n F) := by
  obtain ⟨γ,hγ,hs⟩ := small hC hδ H he
  refine ⟨γ,hγ,?_⟩
  intro v R L h d b j n q fr hd hc hk hq F hf G
  rw [original fr.good fr.box fr.step,← constant G n ENNReal.ofReal_ne_top,
    ← part_add G n _ _ (fun _ => measurable_const),part_mul G n _ ENNReal.ofReal_ne_top]
  refine part_mono G fun π Y => ?_
  obtain ⟨J,h₀,h₁,hr,hj⟩ := hf π Y
  rw [mul_comm]
  exact (hs fr hd hc hk hq h₀ h₁ hr).trans (mul_le_mul_left (add_le_add le_rfl hj) _)

end Bulk.Breakers
