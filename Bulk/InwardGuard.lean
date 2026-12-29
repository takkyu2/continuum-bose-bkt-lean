module

public import Bulk.InwardImages

/-! # Bounding a finite-range repulsion by a single step of the heat flow -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inward
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}


structure Guard (v : Space → ℝ≥0∞) (C R : ℝ) : Prop where
  pos : 0 < C
  radius : 0 < R
  major : ∀ L x, pairValue v L x ≤ ENNReal.ofReal C * pheat L 1 x
  far : ∀ L x, R < torusNorm L x → pairValue v L x = 0

lemma guard (hv : IsRepulsive v) : ∃ C R : ℝ, Guard v C R := by
  obtain ⟨A,hA,ha⟩ := hv.bounded
  obtain ⟨R,hR,hr⟩ := hv.finite_range
  let c := (4 * Real.pi * 1) ^ (-(3 / 2 : ℝ)) * Real.exp (-R^2 / (4 * 1))
  have hc : 0 < c := by unfold c;positivity
  have he (x : Space) : v x ≤ ENNReal.ofReal (A/c) * ENNReal.ofReal (Bulk.heat 1 x) := by
    by_cases h : R < ‖x‖
    · rw [hr _ h];exact zero_le
    refine (ha x).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have ht : c ≤ Bulk.heat 1 x := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [norm_nonneg x]
    exact (div_mul_cancel₀ _ hc.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left ht (show 0 ≤ A/c by positivity))
  refine ⟨A/c,R,by positivity,hR,?_,?_⟩
  · intro L x
    rw [pairValue_eq hv.even,pheat,← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun _ => he _
  intro L x h
  rw [pairValue_eq hv.even]
  exact ENNReal.tsum_eq_zero.mpr fun u => hr _ (h.trans_le (Choice.torusNorm_le L x u))

def potential (v : Space → ℝ≥0∞) (L : ℝ) (l : ℕ) (x y : Space) :=
  ENNReal.ofReal (min (pairValue v L (x-y)) l).toReal

lemma Guard.bound (g : Guard v C R) (L : ℝ) (l : ℕ) (x y : Space) :
    potential v L l x y ≤ ENNReal.ofReal C * hop L 1 x y := by
  rw [hop,pheat_sub_comm]
  exact ENNReal.ofReal_toReal_le.trans ((min_le_left _ _).trans (g.major _ _))

lemma potential_meas (hv : Measurable v) (L : ℝ) (l : ℕ) :
    Measurable (Function.uncurry (potential v L l)) := by
  unfold Function.uncurry potential;fun_prop

end Bulk.Inward
