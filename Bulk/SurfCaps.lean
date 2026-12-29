module

public import Bulk.SurfFinite
public import Bulk.BathBound

/-! # Uniform activities and a subcritical gap in the ideal gas -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset Kernel Limit
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology Fugacity AddOne
variable {h q ξ η u w r₀ M y : ℝ} {P : ℕ → ℝ}

lemma two_caps (hD : 0 < D) (hy : 0 < y) (hy' : y < critical) (he : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, ((n+1:ℕ):ℝ) ≤ D*L^3 →
        step (partZ 0 L) n ≤ Real.exp (s*ε) ∧
        (((n+1:ℕ):ℝ) ≤ y*L^3 → step (partZ 0 L) n ≤ Real.exp (-s)) := by
  obtain ⟨z,hz,hz1,hz'⟩ := solve hy
  have hzl : z < 1 := hz1.lt_of_ne fun h => by
    rw [h,at_one,min_eq_left hy'.le] at hz';exact hy'.ne hz'.symm
  let s := -Real.log z/2
  have hs : 0 < s := by unfold s;exact half_pos (neg_pos.mpr (Real.log_neg hz hzl))
  obtain ⟨w,hw,hw1,hw'⟩ := solve hD
  have h₁ := Bath.ideal_cap Warm.zero_legal hD (mul_pos hs he) hw hw1 hw'
  have h₂ := Bath.ideal_cap Warm.zero_legal hy hs hz hz1 hz'
  simp only [Warm.zero_strength,mul_zero,zero_add] at h₁ h₂
  refine ⟨s,hs,?_⟩
  filter_upwards [h₁,h₂] with L h₁ h₂
  intro n hn
  refine ⟨(h₁ n hn).trans (mul_le_of_le_one_left (Real.exp_pos _).le hw1),
    fun h => (h₂ n h).trans_eq ?_⟩
  rw [← Real.exp_log hz,← Real.exp_add]
  congr 1;unfold s;ring

lemma absorb (hx : 0 < x) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℝ, K ≤ n → n+1 ≤ Real.exp (x*n) := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 x hx).const_mul 2
  rw [mul_zero] at he
  obtain ⟨K,hK⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds one_pos))
  refine ⟨max 1 K,le_max_left _ _,fun n hn => ?_⟩
  obtain ⟨hn,hk⟩ := max_le_iff.mp hn
  have h := hK n hk
  simp only [Real.rpow_one,neg_mul,Real.exp_neg,← mul_assoc,← div_eq_mul_inv] at h
  rw [← mul_div_assoc,div_lt_iff₀ (Real.exp_pos _),one_mul] at h
  linarith

end Bulk.Surf
