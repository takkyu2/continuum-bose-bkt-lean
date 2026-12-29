module

public import Bulk.BathWeight
public import Bulk.BathObstruction

/-! # At twice the mean field, convolution bounds pay all self-interactions on average -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bath
open MeasureTheory Filter Topology Fugacity
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {k j m n i B : ℕ} {L T h I D x y ε η q z : ℝ}
open Finset


lemma tangent (D I x : ℝ) (hz : 0 ≤ z) (k : ℕ) :
    w z k + (D*I+x)*((k:ℝ) * w z k) - I*((k:ℝ)/2*(w z k * cost vacuum k)) ≤
    lower vacuum D I k * (z * Real.exp (2*D*I+x))^k := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp
    (-(k*((cost vacuum k/2+D)*I))+k*(2*D*I+x))) (w_nn hz k)
  rw [lower,mul_pow,← Real.exp_nat_mul,mul_mul_mul_comm,← Real.exp_add]
  unfold w at *
  exact le_trans (le_of_eq (by ring)) he

lemma sufficient (hI : 0 ≤ I) (hD : 0 < D) (hz : 0 ≤ z) (hx : 0 < x)
    (hs : m₀ (w z) B = D) :
    D < ∑ i ∈ range B, lower vacuum D I (i+1) * (z*Real.exp (2*D*I+x))^(i+1) := by
  refine lt_of_lt_of_le ?_ (sum_le_sum (fun i _ => tangent D I x hz (i+1)))
  rw [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hb := budget hz B
  rw [hs] at hb
  have hm := mul_pos hx (gain hD hz hs)
  have ha := mul_le_mul_of_nonneg_left hb hI
  unfold m₀ at hs
  unfold m₁ at hm ha
  linarith only [hs,hm,ha]

lemma limiting (hD : 0 < D) (hI : 0 ≤ I) (he : 0 < ε)
    (hq : 0 < q) (h : ∃ B : ℕ, D < ∑ i ∈ range B, vacuum (i+1)*q^(i+1)) :
    ∃ B : ℕ, ∃ u, 0 < u ∧ u < q*Real.exp (2*D*I+ε) ∧
      D < ∑ i ∈ range B, lower vacuum D I (i+1) * u^(i+1) := by
  obtain ⟨B,z,hz,hzq,hs⟩ := Bath.select hD hq h
  refine ⟨B,z*Real.exp (2*D*I+ε/2),by positivity,?_,sufficient hI hD hz.le (half_pos he) hs⟩
  exact (mul_le_mul_of_nonneg_right hzq (Real.exp_pos _).le).trans_lt
    (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hq)

end Bulk.Bath
