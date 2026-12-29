module

public import Bulk.ThermalFinite
public import Bulk.ThermalRadial
public import Bulk.AxesChange

/-! # Joint finite-volume estimates in the normal phase -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk

open MeasureTheory
open scoped ENNReal
open BoseGas2D.Gas (orbit)

def normalBounds (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ)
    (C c B b : ℝ) (D : ℕ → ℝ) : Prop :=
  let r := ((n+1:ℕ):ℝ)/L^3
  let u := Real.sqrt T * L
  let t := r / (Real.sqrt T)^3
  let p := ((2:ℕ):ℝ) * C * t^2 * u * Real.exp (-c*u)
  let P := boseMean v L T (n+1)
    (fun _ w => if ∃ i, ∑ j, w j i ≠ 0 then 1 else 0)
  0 < (partitionFunction v L T (n+1) 0).re ∧
  (∀ z, 0 ≤ stiffness v L T (n+1) z ∧
    stiffness v L T (n+1) z ≤ C * t * Real.exp (-c*u) * ‖z‖^2) ∧
  P ≤ p ∧
  (∀ z θ,
    let q := (twistedZ v L T (n+1) z θ).re / (partitionFunction v L T (n+1) 0).re
    1 - q ≤ ((2:ℕ):ℝ) * P ∧ (p ≤ 1/((4:ℕ):ℝ) → -Real.log q ≤ ((4:ℕ):ℝ)*p)) ∧
  (∀ x z, (densityMatrix v L T n x (x+z)).im = 0 ∧
    0 ≤ (densityMatrix v L T n x (x+z)).re ∧
    (densityMatrix v L T n x (x+z)).re ≤ C * r * Real.exp (-c * Real.sqrt T * torusNorm L z)) ∧
  (∀ k, 0 ≤ spatialMoment v L T n k ∧ spatialMoment v L T n k * (Real.sqrt T)^k ≤ D k * t) ∧
  tagMean v L T n (fun k => Real.exp (b*k)) ≤ B ∧
  pairProbability v L T n ≤ B / b / n ∧
  ∀ d : ℕ, (d:ℝ) * Real.exp (b*d) * boseMean v L T (n+1)
    (fun π _ => if ∃ i, d ≤ (orbit π i).card then 1 else 0) ≤ ((n+1:ℕ):ℝ) * B

namespace Normal

variable {v : Space → ℝ≥0∞} {L T C c B b : ℝ} {n : ℕ}

lemma event (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : ∀ e, superfluidFraction (Axes.moved e v) L T (n+1) ≤
      C * (size n L / thermal T) * Real.exp (-c * (Real.sqrt T * L))) :
    boseMean v L T (n+1) (fun _ => Axes.nonzero) ≤
      2 * (3*C) * (size n L / (Real.sqrt T)^3)^2 * (Real.sqrt T * L) *
        Real.exp (-c * (Real.sqrt T * L)) := by
  refine (Axes.event_bound hv hL hT (Nat.succ_pos n) h).trans_eq ?_
  rw [thermal_eq hT]
  have hb : 0 < Real.sqrt T := by positivity
  unfold size
  field_simp
  ring_nf
  rw [Real.sq_sqrt hT.le]

def radialBound (C c : ℝ) (k : ℕ) := max 1 (C * radial c k)

theorem together (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hC : 0 < C) (hc : 0 < c) (hb : 0 < b)
    (hs : ∀ e, superfluidFraction (Axes.moved e v) L T (n+1) ≤
      C * (size n L / thermal T) * Real.exp (-c * (Real.sqrt T * L)))
    (hm : ∀ x z, (densityMatrix v L T n x (x+z)).re ≤ C * size n L *
        Real.exp (-c * Real.sqrt T * torusNorm L z))
    (ht : tagMean v L T n (fun k => Real.exp (b*k)) ≤ B) :
    normalBounds v L T n (3*C) c B b (radialBound C c) := by
  have ht' := size_pos n hL
  have hw := event hv hL hT hs
  have hτ := thermal_pos hT
  refine ⟨Tag.partition_pos hv hL hT _,fun z => ?_,hw,fun z θ => ?_,fun x z => ?_,
    fun k => ?_,ht,pair_bound hv hL hT n hb ht,fun d => ?_⟩
  · refine ⟨(Vector.upper hv hL hT _ z).1,(Axes.control hv hL hT _ hs z).trans_eq ?_⟩
    rw [thermal_eq hT]
    unfold size
    ring
  · have h := Axes.change_bound hv hL hT (n+1) z θ
    refine ⟨h,fun hp => Axes.free_change (h.trans (mul_le_mul_of_nonneg_left hw (by norm_num)))
      hp ?_⟩
    positivity
  · obtain ⟨hi,hn,_⟩ := Kernel.density_bounds hv hL hT n x (x+z)
    refine ⟨hi,hn,(hm x z).trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ 3*C) ht'.le) (Real.exp_pos _).le
  · refine ⟨Kernel.moment_nonneg hv hL hT n k,(moments hv hL hT hC hc hm k).trans ?_⟩
    rw [thermal_eq hT]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg ht'.le (by positivity))
  · exact (Tag.event hv hL hT n d hb.le).trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))

end Normal

end Bulk
