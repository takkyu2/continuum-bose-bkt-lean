module

public import Bulk.ReefEnergy

/-! # Convexity charges each interaction at most twice after exponentiation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S U : Finset (Fin n)} {i l : Fin n}

lemma chord (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    Real.exp a - 1 ≤ a * ((Real.exp b - 1) / b) := by
  have hd : a/b ≤ 1 := (div_le_one hb).mpr hab
  have he := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ b)
    (sub_nonneg.mpr hd) (div_nonneg ha hb.le) (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one,div_mul_cancel₀ _ hb.ne'] at he
  rw [show a * ((Real.exp b - 1)/b) = (a/b)*Real.exp b - a/b by ring]
  linarith

lemma chord_sum (S : Finset (Fin n)) {x : Fin n → ℝ} (hb : 0 ≤ b)
    (hx : ∀ i ∈ S, 0 ≤ x i) (h : ∀ i ∈ S, x i ≤ b)
    (hu : (∑ i ∈ S, x i) ≤ 2*b) :
    (∑ i ∈ S, Real.exp (x i)) + 2 ≤ S.card + 2 * Real.exp b := by
  rcases hb.eq_or_lt with he|hb
  · subst b
    have : (∑ i ∈ S, Real.exp (x i)) = ∑ _ ∈ S, (1:ℝ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [le_antisymm (h i hi) (hx i hi),Real.exp_zero]
    simp [this,add_comm]
  have hy := sum_le_sum (s:=S) (fun i hi => chord (hx i hi) (h i hi) hb)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_mul] at hy
  have hz := mul_le_mul_of_nonneg_right hu
    (div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hb.le)) hb.le)
  rw [show 2*b*((Real.exp b - 1)/b) = 2*(Real.exp b-1) by field_simp] at hz
  linarith

theorem exponent (S : Finset (Fin n)) {x : Fin n → ℝ} (a : ℝ) (hb : 0 ≤ b)
    (hx : ∀ i ∈ S, 0 ≤ x i) (h : ∀ i ∈ S, x i ≤ b)
    (hu : (∑ i ∈ S, x i) ≤ 2*b) :
    (∑ i ∈ S, ENNReal.ofReal (Real.exp (a+x i))) + 2*ENNReal.ofReal (Real.exp a) ≤
      S.card * ENNReal.ofReal (Real.exp a) + 2*ENNReal.ofReal (Real.exp (a+b)) := by
  have hp (x : ℝ) := (Real.exp_pos x).le
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp _),← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (sum_nonneg fun i _ => hp _) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [Real.exp_add,← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left (chord_sum S hb hx h hu) (hp a)]

end Bulk.Reef
