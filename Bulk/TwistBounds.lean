module

public import Bulk.TwistOrder
public import Bulk.TwistSmooth

/-! # Two-sided comparisons of the normalized response -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

open Filter Topology

def quad (a : ℝ) (x : ℝ) := a * x ^ 2

theorem quad_data (a : ℝ) :
    Differentiable ℝ (quad a) ∧ DifferentiableAt ℝ (deriv (quad a)) 0 ∧ deriv (quad a) 0 = 0 ∧
    iteratedDeriv 2 (quad a) 0 = 2*a := by
  have hd (x) : HasDerivAt (quad a) (a * (2*x)) x := by
    unfold quad
    simpa using ((hasDerivAt_id' x).pow 2).const_mul a
  have he : deriv (quad a) = fun x => a * (2*x) := funext fun x => (hd x).deriv
  have hs : HasDerivAt (deriv (quad a)) (a * 2) 0 := by
    rw [he]
    exact (hasDerivAt_const_mul (2:ℝ)).const_mul _
  refine ⟨fun x => (hd x).differentiableAt,hs.differentiableAt,by simp [he],?_⟩
  rw [iteratedDeriv_succ,iteratedDeriv_one,hs.deriv,mul_comm]

theorem change_eq (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Space) (θ : ℝ) :
    response v L T n z θ - response v L T n z 0 =
      -T * Real.log ((twistedZ v L T n z θ).re / (partitionFunction v L T n 0).re) := by
  rw [response,response,zero hv.measurable hL hT,Real.log_div
    (all_angles hv hL hT n z θ).1.ne' (Tag.partition_pos hv hL hT n).ne',mul_sub]

theorem upper (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Space) :
    0 ≤ stiffness v L T n z ∧ stiffness v L T n z ≤ ‖z‖ ^ 2 := by
  obtain ⟨h₀,h₀',hc,_⟩ := smooth hv hL hT n z
  have h (θ : ℝ) : 0 ≤ response v L T n z θ - response v L T n z 0 ∧
      response v L T n z θ - response v L T n z 0 ≤ quad (n/L^2*‖z‖^2) θ := by
    rw [change_eq hv hL hT]
    exact (all_angles hv hL hT n z θ).2
  change 0 ≤ L^2 / (2*n) * iteratedDeriv 2 (response v L T n z) 0 ∧
    L^2 / (2*n) * iteratedDeriv 2 (response v L T n z) 0 ≤ _
  refine ⟨mul_nonneg (by positivity) (bound_min h₀ h₀' hc
    (.of_forall fun θ => sub_nonneg.mp (h θ).1)),?_⟩
  obtain ⟨h₁,h₁',hc',he⟩ := quad_data (n/L^2*‖z‖^2)
  have hb := bound_order h₀ h₀' h₁ h₁' (hc.trans hc'.symm)
    (.of_forall fun θ => by simpa [quad] using (h θ).2)
  rw [he] at hb
  by_cases hn : n = 0
  · simp [hn]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ L^2 / (2*n))).trans_eq ?_
  field_simp

end Bulk.Vector
