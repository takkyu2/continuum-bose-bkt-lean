module

public import Bulk.BreakersRoot

/-! # A nonnegative one-leg upper bound for the disturbance -/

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

def off (G : Model (Leg j)) (i : Fin n) (Y : Paths n j) (P : Leg j) :=
  ∑ a ∈ univ.erase i, G.E P (Y a)

lemma off_meas (G : Model (Leg j)) (i : Fin n) (Y : Paths n j) : Measurable (off G i Y) :=
  measurable_fun_sum _ fun _ _ => Anchor.apply₂ G.pair measurable_id measurable_const

lemma off_le (G : Model (Leg j)) (i : Fin n) (Y : Paths n j) : off G i Y ≤ field G Y :=
  fun P => sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun a _ _ => G.pos P (Y a))

def count (G : Model (Leg j)) (q : ℕ) (i : Fin n) (Y : Paths n j) :=
  ∫⁻ Q, ENNReal.ofReal (G.E (Y i) Q) ∂rooted G q (paid (off G i Y))

lemma count_eq (G : Model (Leg j)) (q : ℕ) (i : Fin n) (Y : Paths n j) :
    count G q i Y =
      ∑ r ∈ range q, ∫⁻ Z, loop G r Z * hit (off G i Y) Z *
        (∑ a, ENNReal.ofReal (G.E (Y i) (Z a))) ∂Measure.pi fun _ => G.μ :=
  formula G q (paid_meas (off_meas G i Y))
    (show Measurable fun Q => ENNReal.ofReal (G.E (Y i) Q) from
      (Anchor.apply₂ G.pair measurable_const measurable_id).ennreal_ofReal)

lemma count_meas (G : Model (Leg j)) (q : ℕ) (i : Fin n) : Measurable (count G q i) := by
  rw [show count G q i = fun Y => count G q i Y from rfl]
  simp_rw [count_eq G q i]
  refine measurable_fun_sum _ fun r _ => ?_
  have hh : Measurable fun t : Paths n j × Paths (r+1) j => amt (off G i t.1) t.2 :=
    measurable_fun_sum _ fun a _ => measurable_fun_sum _ fun w _ =>
      G.pair.comp (f:=fun t : Paths n j × Paths (r+1) j => (t.2 a, t.1 w)) (by fun_prop)
  have hk : Measurable fun t : Paths n j × Paths (r+1) j =>
      ∑ a, ENNReal.ofReal (G.E (t.1 i) (t.2 a)) :=
    measurable_fun_sum _ fun a _ =>
      (G.pair.comp (f:=fun t : Paths n j × Paths (r+1) j => (t.1 i,t.2 a)) (by fun_prop)).ennreal_ofReal
  exact (((loop_meas G _).comp measurable_snd).mul
    (measurable_const.sub hh.neg.exp).ennreal_ofReal |>.mul hk).lintegral_prod_right'

lemma redraw (G : Model (Leg j)) (q : ℕ) (i : Fin n) (Y : Paths n j) (P : Leg j) :
    count G q i (update Y i P) =
      ∫⁻ Q, ENNReal.ofReal (G.E P Q) ∂rooted G q (paid (off G i Y)) := by
  have he : off G i (update Y i P) = off G i Y := by
    funext Q
    exact sum_congr rfl fun a h => by rw [Function.update_of_ne (mem_erase.mp h).1]
  rw [count,he,Function.update_self]

lemma dominate (G : Model (Leg j)) (q : ℕ) (S : Finset (Fin n)) (Y : Paths n j)
    (g w : Leg j → ℝ)
    (hg : ∀ P, g P ≤ ∑ i ∈ S, G.E P (Y i)) (hw : ∀ i ∈ S, w ≤ off G i Y) :
    disturbance G q g w ≤ ∑ i ∈ S, count G q i Y := by
  simp_rw [count_eq G q]
  rw [sum_comm (s:=S)]
  refine sum_le_sum fun r _ => ?_
  have he (i : Fin n) : Measurable fun Z : Paths (r+1) j =>
      loop G r Z * hit (off G i Y) Z * (∑ a, ENNReal.ofReal (G.E (Y i) (Z a))) :=
    ((loop_meas G _).mul (hit_meas (off_meas G i Y) _)).mul (measurable_fun_sum _ fun a _ =>
      (Anchor.apply₂ G.pair measurable_const (measurable_pi_apply a)).ennreal_ofReal)
  rw [← lintegral_finsetSum _ (fun i _ => he i)]
  refine lintegral_mono fun Z => ?_
  have hb : hit g Z ≤ ∑ i ∈ S, ∑ a, ENNReal.ofReal (G.E (Y i) (Z a)) := by
    refine (hit_amt g Z).trans ((ENNReal.ofReal_le_ofReal (sum_le_sum fun a _ =>
      hg (Z a))).trans_eq ?_)
    rw [sum_comm,ENNReal.ofReal_sum_of_nonneg (fun i _ => sum_nonneg fun a _ => G.pos _ _)]
    exact sum_congr rfl fun i _ => by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => G.pos _ _)]
      exact sum_congr rfl fun a _ => congrArg ENNReal.ofReal (G.symm ..)
  rw [mul_right_comm]
  refine (mul_le_mul_right hb _).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_left (mul_le_mul_right
    (paid_mono (hw i hi) r Z) _) _

end Bulk.Breakers
