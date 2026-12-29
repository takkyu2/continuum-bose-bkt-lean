module

public import Bulk.BreakersRisk

/-! # Summing the bridge cost first over separated labels -/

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

def law (G : Model (Leg j)) (q : ℕ) (Y : Paths n j) (i : Fin n) :=
  rooted G q (paid (off G i Y))

instance (G : Model (Leg j)) (q : ℕ) (Y : Paths n j) (i : Fin n) :
    SFinite (law G q Y i) := by unfold law;infer_instance

lemma edge (fr : Frame v C R L h d b δ j)
    (hc : turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d))
    (Y : Paths n j) (π : Perm (Fin n)) (J : Finset (Fin n)) (w : Fin (j+1)) :
    let l := Kernel.cutoff fr.good fr.box
    let G := gas fr.good fr.box fr.step j
    (∑ i ∈ J, bridge L h (Y i 0) (Y (π i) 0) (rate v L l (law G q Y i) w)) ≤
      n * (ENNReal.ofReal (crest (duration h j)) *
        (ENNReal.ofReal (2*d) * ENNReal.ofReal (strength v))) := by
  intro l G
  have he (i : Fin n) : bridge L h (Y i 0) (Y (π i) 0) (rate v L l (law G q Y i) w) ≤
      ENNReal.ofReal (crest (duration h j)) *
        (ENNReal.ofReal (2*d) * ENNReal.ofReal (strength v)) := by
    refine le_trans ?_ (mul_le_mul_left (cap fr.size (duration_pos fr.step j) le_rfl
      (Y i 0) (Y (π i) 0)) _)
    rw [duration,← Canal.mass fr.box fr.step (Y i 0) (Y (π i) 0) j,bridge,bridge,
      ← lintegral_mul_const _ (show Measurable (fun P : Leg j =>
        LoopBounds.arc L h h (Y (π i) 0) P * 1) by fun_prop)]
    refine lintegral_mono fun P => ?_
    rw [mul_one]
    exact mul_le_mul_right (one_probe fr.good fr.box fr.step hc w (P w) (off G i Y)) _
  refine (sum_le_sum_of_subset (subset_univ J)).trans ((sum_le_sum fun i _ => he i).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma spaced_free (fr : Frame v C R L h d b δ j) [SFinite μ]
    (h₀ : Spaced L b J (fun i => Y i 0)) (h₁ : Spaced L b J (fun i => Y (π i) 0))
    (l : ℕ) (w : Fin (j+1)) :
    (∑ i ∈ J, bridge L h (Y i 0) (Y (π i) 0) (rate v L l μ w)) ≤
      ENNReal.ofReal (C*crest (duration h j/2)) * ENNReal.ofReal (Porch.limit b (gap h w)) *
        μ Set.univ := by
  have hm (i : Fin n) : Measurable fun Q : Leg j =>
      bridge L h (Y i 0) (Y (π i) 0) (fun P => potential v L l (P w) (Q w)) := by
    have hf : Measurable (fun t : Leg j × Leg j => LoopBounds.arc L h h (Y (π i) 0) t.1 *
        potential v L l (t.1 w) (t.2 w)) :=
      ((arc_meas _ _ _ _).comp measurable_fst).mul (double fr.good.measurable L l w)
    exact hf.lintegral_prod_left'
  simp_rw [swap_rate fr.good.measurable L h l]
  rw [← lintegral_finsetSum _ (fun i _ => hm i),← lintegral_const]
  exact lintegral_mono fun Q => many fr.major fr.step fr.radius fr.size fr.fits h₀ h₁ (Q w) l w

lemma inner (fr : Frame v C R L h d b δ j) (hd : 0 < d)
    (hc : turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d))
    (h₀ : Spaced L b J (fun i => Y i 0)) (h₁ : Spaced L b J (fun i => Y (π i) 0))
    (w : Fin (j+1)) :
    let l := Kernel.cutoff fr.good fr.box
    let G := gas fr.good fr.box fr.step j
    (∑ i ∈ J, bridge L h (Y i 0) (Y (π i) 0) (rate v L l (law G q Y i) w)) ≤
      ENNReal.ofReal (C*crest (duration h j/2)) * ENNReal.ofReal (Porch.limit b (gap h w)) *
        (q * ENNReal.ofReal (n*(2*d*(duration h j*strength v)))) := by
  intro l G
  let μ := rooted G q (paid (field G Y))
  have he (i : Fin n) : law G q Y i ≤ μ := mono _ _ (paid_mono (off_le G i Y))
  have hm : μ Set.univ ≤ q * ENNReal.ofReal (n*(2*d*(duration h j*strength v))) := by
    have hj := Inshore.cost fr.good fr.box fr.step hd hc Y
    rw [Fintype.card_fin] at hj
    exact (mass G q (field_meas G Y)).trans (mul_le_mul_right hj _)
  refine le_trans ?_ ((spaced_free (μ:=μ) fr h₀ h₁ l w).trans (mul_le_mul_right hm _))
  refine sum_le_sum fun i _ => lintegral_mono fun P => ?_
  exact mul_le_mul_right (lintegral_mono' (he i) le_rfl) _

end Bulk.Breakers
