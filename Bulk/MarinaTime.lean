module

public import Bulk.MarinaAverage

/-! # Fixed-permutation rotation and removal of the conditional expectation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Marina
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

open Sail (path trail)
open Deck (flag)
open Fairway (returns escapes)
open Surfside (Spaced Frame)
open Breakers (Z)
open Cove (Vec)
open Classical
variable {σ : Perm ι} {w₀ i₀ : ι} {f : ι → κ} {J J' I₀ : Finset (Fin n)}
    {G : Model (Leg j)} {γ ξ χ ζ : ℝ}

variable {F₀ : Vec Space n → ℝ≥0∞} {w : Fin (j+1)} {l₀ : Fin n}
open Surfside (pivot reward Within)
open Porch (slice)

def dot (v : Space → ℝ≥0∞) (L : ℝ) (l k : ℕ) (w : Fin (j+1))
    (π : Perm (Fin n)) (Y : Paths n j) :=
  score π k fun i z => potential v L l (Y i w) (Y z w)

def contact (G : Model (Leg j)) (k : ℕ) (π : Perm (Fin n)) (Y : Paths n j) :=
  score π k fun i z => ENNReal.ofReal (G.E (Y i) (Y z))

lemma dot_meas (hv : Measurable v) (L : ℝ) (l k : ℕ) (w : Fin (j+1))
    (π : Perm (Fin n)) : Measurable (dot v L l k w π) := by
  unfold dot score
  exact measurable_fun_sum _ fun i _ => measurable_fun_sum _ fun z _ =>
    measurable_const.mul (Anchor.apply₂ (potential_meas hv L l) (by fun_prop) (by fun_prop))

lemma contact_meas (G : Model (Leg j)) (k : ℕ) (π : Perm (Fin n)) :
    Measurable (contact G k π) := by
  unfold contact score
  exact measurable_fun_sum _ fun i _ => measurable_fun_sum _ fun z _ =>
    measurable_const.mul ((Anchor.apply₂ G.pair (measurable_pi_apply i)
      (measurable_pi_apply z)).ennreal_ofReal)

lemma advance (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (n : ℕ)
    (F : Perm (Fin n) → Vec Space n → ℝ≥0∞) (u : Fin (j+1)) :
    let G := gas hv hL hh j
    part G n (fun π Y => F π (fun i => Y i u)) =
      part G n (fun π Y => F π (fun i => Y i 0)) := by
  intro G
  induction u using Fin.induction with
  | zero => rfl
  | succ u ih =>
    refine Eq.trans ?_ ih
    unfold part
    refine congrArg (_ * ·) (sum_congr rfl fun π _ => ?_)
    refine Eq.trans ?_ (Porch.preserve (j:=j) L π (fun Y =>
      Shore.dens G.M G.E π Y * F π (fun i => Y i u.castSucc)))
    refine lintegral_congr fun Y => ?_
    have he : (fun i => Porch.rotate π Y i u.castSucc) = (fun i => Y i u.succ) := by
      funext i
      rw [Porch.shift,BoseGas2D.Gas.LoopBounds.blockNext,
        dite_eq_left (show u.castSucc.val+1 < j+1 from Nat.succ_lt_succ u.isLt)]
      rfl
    simp only [he]
    exact congrArg (· * _) (Porch.weights v L h (Kernel.cutoff hv hL) π Y).symm

lemma time (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (n k : ℕ)
    (u w : Fin (j+1)) :
    let G := gas hv hL hh j
    let l := Kernel.cutoff hv hL
    part G n (dot v L l k u) = part G n (dot v L l k w) := by
  intro G l
  let F (π : Perm (Fin n)) (P : Vec Space n) :=
    score π k fun i z => potential v L l (P i) (P z)
  exact (advance hv hL hh n F u).trans (advance hv hL hh n F w).symm

lemma refund (ha : a+1 = 2*(j+1)) (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (n k : ℕ) :
    let G := gas hv hL hh a
    let l := Kernel.cutoff hv hL
    part G n (check ha v L h l k) = part G n (dot v L l k (pivot ha)) := by
  intro G l
  let P (i z : Fin n) (_π : Perm (Fin n)) := Surfside.mark ha v L l i z
  let Q (i z : Fin n) (π : Perm (Fin n)) := expect v L h l π i (P i z π)
  have hp (i z π) : Measurable (P i z π) := Surfside.mark_meas ha hv.measurable L l i z
  have hq (i z π) : Measurable (Q i z π) := expect_meas hv.measurable _ _ _ _ _ (hp i z π)
  let F (P : Fin n → Fin n → Perm (Fin n) → Paths n a → ℝ≥0∞)
      (i z : Fin n) (π : Perm (Fin n)) (Y : Paths n a) :=
    flag (Apart π k i z) * P i z π Y
  have sum (M : Fin n → Fin n → Perm (Fin n) → Paths n a → ℝ≥0∞)
      (hm : ∀ i z π, Measurable (M i z π)) :
      part G n (fun π Y => score π k (fun i z => M i z π Y)) =
      ∑ i, ∑ z, part G n (F M i z) := by
    have hm' (i z π) : Measurable (F M i z π) := measurable_const.mul (hm i z π)
    unfold score
    simp_rw [part_sum G n (F M _) univ (fun _ _ => hm' _ _)]
    exact (part_sum G n (fun i π Y => ∑ z, F M i z π Y) univ (fun i _ π =>
      measurable_fun_sum _ fun z _ => hm' i z π)).symm
  refine (sum Q hq).trans (Eq.trans ?_ (sum P hp).symm)
  refine sum_congr rfl fun i _ => sum_congr rfl fun z _ => congrArg (_ * ·)
    (sum_congr rfl fun π _ => ?_)
  by_cases he : Apart π k i z
  · simp only [F,flag,he,↓reduceIte,one_mul]
    exact preserve hv.measurable hL hh l π i (hp i z π)
  simp [F,flag,he]

end Bulk.Marina
