module

public import Bulk.InwardEnergy

/-! # Separating the common phase from the ordered pair of legs -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inward
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Bay Haven
variable {μ ν : Measure (Paths n j)} {x' y' : Space} {P Q : Paths n j}


lemma sum_both [Fintype ι] [SFinite ν] (F : ι → Paths n j → Paths n j → ℝ≥0∞)
    (hm : ∀ i, Measurable (Function.uncurry (F i))) :
    (∫⁻ P, ∫⁻ Q, ∑ i, F i P Q ∂ν ∂μ) = ∑ i, ∫⁻ P, ∫⁻ Q, F i P Q ∂ν ∂μ := by
  have hs (P : Paths n j) : (∫⁻ Q, ∑ i, F i P Q ∂ν) = ∑ i, ∫⁻ Q, F i P Q ∂ν :=
    lintegral_finsetSum _ fun i _ => (hm i).comp measurable_prodMk_left
  simp_rw [hs]
  exact lintegral_finsetSum _ fun i _ => (hm i).lintegral_prod_right'

lemma cross_eq (v : Space → ℝ≥0∞) (L : ℝ) (hh : 0 < h)
    (l : ℕ) (P Q : Paths n j) :
    ENNReal.ofReal (cross v L h l P Q) = ENNReal.ofReal h *
      ∑ u, ∑ i, ∑ w, potential v L l (P i u) (Q w u) := by
  have ht (i w) : ENNReal.ofReal (legEnergy v L h l (P i) (Q w)) =
      ENNReal.ofReal h * ∑ u, potential v L l (P i u) (Q w u) := by
    rw [legEnergy,ENNReal.ofReal_mul hh.le,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    rfl
  rw [cross,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sum_nonneg fun _ _ =>
    legEnergy_nonneg _ _ hh.le _ _ _)]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => legEnergy_nonneg _ _ hh.le _ _ _),ht,
    ← Finset.mul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

lemma contact_eq (hv : Measurable v) (L : ℝ) (hh : 0 < h) (l : ℕ)
    (μ ν : Measure (Paths n j)) [SFinite ν] :
    (system hv L hh l n j).contact μ ν = ENNReal.ofReal h *
      ∑ u, ∑ i, ∑ w, ∫⁻ P, ∫⁻ Q, potential v L l (P i u) (Q w u) ∂ν ∂μ := by
  let F := fun (u : Fin (j+1)) (i w : Fin n) (P Q : Paths n j) => potential v L l (P i u) (Q w u)
  have hm (u i w) : Measurable (Function.uncurry (F u i w)) := by
    unfold Function.uncurry F
    exact Anchor.apply₂ (potential_meas hv L l) (by fun_prop) (by fun_prop)
  change (∫⁻ P, ∫⁻ Q, ENNReal.ofReal (cross v L h l P Q) ∂ν ∂μ) = _
  simp_rw [cross_eq _ _ hh,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [sum_both (fun u P Q => ∑ i, ∑ w, F u i w P Q)
    (fun u => Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun w _ => hm u i w)]
  refine congrArg (_ * ·) (sum_congr rfl fun u _ => ?_)
  rw [sum_both (fun i P Q => ∑ w, F u i w P Q)
    (fun i => Finset.measurable_sum _ fun w _ => hm u i w)]
  exact sum_congr rfl fun i _ => sum_both (F u i) (hm u i)

end Bulk.Inward
