module

public import Bulk.ForgeAverage

/-! # Cost of one neighbour for a frozen string -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Forge
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Bay (Paths)
open Haven
variable {μ ν : Measure (Paths n j)} {x' y' : Space} {P Q : Paths n j}
open Inward
variable {S : Finset ι} {X Y : ι → Space} {M z₀ : ℝ}
variable {U₁ U₂ : Finset Space} {π : Perm (Fin n)}


lemma single (g : Guard v C R)
    (hp : Smooth L h B x y μ) (P : Paths n j) (l : ℕ)
    (u : Fin (j+1)) (i w : Fin n) :
    (∫⁻ Q, potential v L l (P i u) (Q w u) ∂μ) ≤
      ENNReal.ofReal (C*B) * hop L (age (duration h j) (phase h u) w+1) (P i u)
        (source (duration h j) (phase h u) w x y) := by
  refine le_trans (lintegral_mono fun Q => g.bound L l (P i u) (Q w u)) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul g.pos.le,mul_assoc]
  exact mul_le_mul_right ((hp w u).flip one_pos _) _

lemma cross (hv : Measurable v) (g : Guard v C R) (hh : 0 < h)
    (hp : Smooth L h B x y μ) (P : Paths n j) (l : ℕ) :
    (∫⁻ Q, ENNReal.ofReal (Inward.cross v L h l P Q) ∂μ) ≤
      ENNReal.ofReal (C*B) * (ENNReal.ofReal h * ∑ u, ∑ i, ∑ w : Fin n,
        hop L (age (duration h j) (phase h u) w+1) (P i u)
        (source (duration h j) (phase h u) w x y)) := by
  have he (u i w) : Measurable (fun Q : Paths n j => potential v L l (P i u) (Q w u)) :=
    Anchor.apply₂ (potential_meas hv L l) measurable_const (by fun_prop)
  simp_rw [cross_eq _ _ hh,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [mul_left_comm,lintegral_finsetSum _ fun u _ => Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun w _ => he u i w]
  apply mul_le_mul_right
  rw [Finset.mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun w _ => he u i w,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [lintegral_finsetSum _ fun w _ => he u i w,Finset.mul_sum]
  exact sum_le_sum fun w _ => single g hp P l u i w

end Bulk.Forge
