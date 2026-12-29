module

public import Bulk.CabinHazard

/-! # An exterior leg can be charged at the two terminals -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cabin
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)


lemma one_cost (hv : Measurable v) (g : Guard v C R) (hL : 0 < L) (hr : R ≤ r)
    (hh : 0 < h) (hb : 0 ≤ B) (hy : torusNorm L (y-x) ≤ r) (l : ℕ)
    {μ : Measure (Paths n j)} (hp : ∀ᵐ P ∂μ, Inside L r x P)
    (hf : Smooth L h B x y μ) (i : Fin n) (Q : Leg j) :
    (∫⁻ P, ENNReal.ofReal (legEnergy v L h l (P i) Q) ∂μ) ≤
      ENNReal.ofReal (C*B * (h * visit L h r x i Q + h * visit L h r y i Q)) := by
  let F (u : Fin (j+1)) (P : Paths n j) := (min (pairValue v L (P i u - Q u)) l).toReal
  let A (z : Space) (u : Fin (j+1)) :=
    focus L r (age (duration h j) (phase h u) i) z (Q u)
  have hm (u) : Measurable (F u) := (measurable_pair hv L l).comp (by fun_prop)
  have he (u : Fin (j+1)) : (∫⁻ P, ENNReal.ofReal (F u P) ∂μ) ≤ ENNReal.ofReal (C*B * (A x u+A y u)) := by
    let z := source (duration h j) (phase h u) i x y
    have hz : z = x ∨ z = y := by unfold z source;split <;> simp
    have ha : torusNorm L (z-x) ≤ r := by
      rcases hz with he|he
      · rw [he,sub_self]
        have hd := Choice.torusNorm_le L 0 0
        rw [period_zero,add_zero,norm_zero] at hd
        exact hd.trans (g.radius.le.trans hr)
      rwa [he]
    have hu := age_nn (duration_pos hh j) (phase_nn hh u) (phase_le hh u) i
    have h' : A z u ≤ A x u + A y u := by
      rcases hz with he|he
      · rw [he];exact le_add_of_nonneg_right (focus_nn _ _ _ _ _)
      rw [he];exact le_add_of_nonneg_left (focus_nn _ _ _ _ _)
    rw [ENNReal.ofReal_mul (mul_nonneg g.pos.le hb)]
    exact (focus_cost g hL hr hu ha l (Q u) hp i u (hf i u)).trans
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal h') _)
  have hh' := summed F hm (fun _ _ => ENNReal.toReal_nonneg)
    (fun u => C*B * (A x u+A y u)) (fun _ => mul_nonneg (mul_nonneg g.pos.le hb)
      (add_nonneg (focus_nn _ _ _ _ _) (focus_nn _ _ _ _ _))) he
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hh'
  simp_rw [legEnergy,ENNReal.ofReal_mul hh.le,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hh' _).trans ?_
  rw [← ENNReal.ofReal_mul hh.le,mul_left_comm h,mul_add]
  exact le_rfl

end Bulk.Cabin
