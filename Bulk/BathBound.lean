module

public import Bulk.BathTangent

/-! # Uniform canonical activity cap beyond any finite ideal obstruction -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bath
open MeasureTheory Filter Topology Fugacity
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {k j m n i B : ℕ} {L T h I D x y ε η q z : ℝ}
open Finset
open AddOne

lemma lim_lower (D I : ℝ) (k : ℕ) :
    Tendsto (fun L => lower (atHeat L) D I k) atTop (𝓝 (lower vacuum D I k)) := by
  unfold lower
  have h : Continuous fun y : ℝ => vacuum k * Real.exp (-(k*((y/2+D)*I))) := by fun_prop
  exact h.continuousAt.tendsto.comp (lim_cost k)

theorem bound (hv : IsRepulsive v) (hD : 0 < D) (he : 0 < ε)
    (hq : 0 < q) (h : ∃ B : ℕ, D < ∑ i ∈ range B, vacuum (i+1)*q^(i+1)) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, ((n+1:ℕ):ℝ) ≤ D*L^3 →
      step (partZ v L) n ≤ q*Real.exp (2*D*strength v+ε) := by
  obtain ⟨C,hC,hs⟩ := AddOne.continuous hv hD one_pos
  let I := strength v
  let z := q*Real.exp (2*D*I+ε)
  obtain ⟨B,u,hu,huz,hB⟩ := limiting hD (strength_nn v) he hq h
  have hz : 0 < z := hu.trans huz
  have h₀ := tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0) (α:=ℝ)
  have ht : Tendsto (fun L => ∑ i ∈ range B, lower (atHeat L) D I (i+1)*u^(i+1))
      atTop (𝓝 (∑ i ∈ range B, lower vacuum D I (i+1)*u^(i+1))) :=
    tendsto_finsetSum _ fun i _ => (lim_lower D I (i+1)).mul_const _
  have hp := lower_pos vacuum D I (by decide : 1 ≤ 1)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (lt_mem_nhds hB),
    ((tendsto_const_nhds (x:=(B:ℝ)*C)).div_atTop h₀).eventually
      (gt_mem_nhds (sub_pos.mpr huz : 0 < z - u)),
    ((tendsto_const_nhds (x:=(B:ℝ))).div_atTop h₀).eventually
      (gt_mem_nhds (half_pos (mul_pos hz hp))),
    ((lim_lower D I 1).const_mul z).eventually
      (lt_mem_nhds (half_lt_self (mul_pos hz hp)))] with L hL hl h₁ h₂ h₃
  intro n hn
  have hstep : slow (partZ v L) (C/L^3) (n+1) :=
    fun i hi => hs L i (by simpa using hL) ((Nat.cast_le.mpr hi).trans hn)
  refine Bath.control hv hL hD hC hn hstep hu huz ?_ (h₂.le.trans h₃.le) hl
  rw [← mul_div_assoc]
  exact h₁.le

lemma cross (hD : 0 < D) (hz : 0 < z) (h1 : z ≤ 1) (hr : series z = min D critical)
    (hq : z < q) : ∃ B : ℕ, D < ∑ i ∈ range B, vacuum (i+1)*q^(i+1) := by
  by_cases hq' : 1 < q
  · exact above_one hD hq'
  have hq1 := le_of_not_gt hq'
  have h₁ := strict hz.le hq hq1
  have hd : D ≤ critical := by
    by_contra! h
    rw [hr,min_eq_right h.le] at h₁
    have hu : series q ≤ series 1 := by
      rcases hq1.eq_or_lt with rfl|hh
      · exact le_rfl
      exact (strict (hz.trans hq).le hh le_rfl).le
    rw [at_one] at hu
    exact h₁.not_ge hu
  rw [hr,min_eq_left hd] at h₁
  exact obstacle (hz.trans hq).le hq1 h₁

theorem ideal_cap (hv : IsRepulsive v) (hD : 0 < D) (he : 0 < ε)
    (hz : 0 < z) (h1 : z ≤ 1) (hr : series z = min D critical) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, ((n+1:ℕ):ℝ) ≤ D*L^3 →
      step (partZ v L) n ≤ z*Real.exp (2*D*strength v+ε) := by
  have hq : z < z*Real.exp (ε/2) := lt_mul_of_one_lt_right hz
    (Real.one_lt_exp_iff.mpr (half_pos he))
  have h := bound hv hD (half_pos he) (hz.trans hq) (cross hD hz h1 hr hq)
  rw [mul_assoc z,← Real.exp_add,show ε/2+(2*D*strength v+ε/2) = 2*D*strength v+ε by ring] at h
  exact h

end Bulk.Bath
