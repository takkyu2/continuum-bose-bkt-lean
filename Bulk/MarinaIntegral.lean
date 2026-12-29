module

public import Bulk.MarinaTime

/-! # The time-integrated interaction of eligible long labels -/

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

lemma integral (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (k : ℕ)
    (π : Perm (Fin n)) (Y : Paths n j) :
    contact (gas hv hL hh j) k π Y =
    ENNReal.ofReal h * ∑ u, dot v L (Kernel.cutoff hv hL) k u π Y := by
  unfold contact dot score
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (u : Fin (j+1)) (i : Fin n) =>
    ∑ z : Fin n, flag (Apart π k i z) *
      potential v L (Kernel.cutoff hv hL) (Y i u) (Y z u)),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  change flag _ * ENNReal.ofReal (legEnergy v L h (Kernel.cutoff hv hL) (Y i) (Y z)) = _
  rw [legEnergy,ENNReal.ofReal_mul hh.le,ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg),
    ← mul_sum,mul_left_comm]
  rfl

lemma original (ha : a+1 = 2*(j+1)) (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (n k : ℕ) :
    let G := gas hv hL hh a
    let l := Kernel.cutoff hv hL
    part G n (contact G k) = ENNReal.ofReal (duration h a) * part G n (check ha v L h l k) := by
  intro G l
  rw [refund ha hv hL hh]
  have he : contact G k (n:=n) = (fun π Y =>
      ENNReal.ofReal h * ∑ u, dot v L l k u π Y) :=
    funext fun π => funext fun Y => integral hv hL hh k π Y
  rw [he,← part_mul G n _ ENNReal.ofReal_ne_top,← part_sum G n (dot v L l k) univ
    (fun u _ => dot_meas hv.measurable _ _ _ u)]
  have hu (u : Fin (a+1)) : part G n (dot v L l k u) =
      part G n (dot v L l k (pivot ha)) := time hv hL hh n k _ _
  rw [sum_congr rfl (fun u _ => hu u),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    duration,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,mul_left_comm,mul_assoc]

end Bulk.Marina
