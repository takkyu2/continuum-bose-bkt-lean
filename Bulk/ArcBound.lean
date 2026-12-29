module

public import Bulk.ArcObstruction
public import Bulk.RatioChemical

/-! # Thermodynamic upper bound for each canonical activity at unit temperature -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Arc
open MeasureTheory Set Filter Topology Fugacity
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {k j m n i B : ℕ} {L T h I D x y ε η q z : ℝ}
open Finset AddOne

lemma cancel (D I x : ℝ) (i : ℕ) :
    lower D I i * Real.exp ((Arc.rate+D)*I+x)^i = vacuum i * Real.exp x ^ i := by
  rw [lower,mul_assoc,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  ring_nf

theorem unit_cap (hv : IsRepulsive v) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, ((n+1:ℕ):ℝ) ≤ D*L^3 →
      step (partZ v L) n ≤ Real.exp ((Arc.rate + D)*strength v + ε) := by
  obtain ⟨C,hC,hs⟩ := AddOne.continuous hv hD one_pos
  let x := (Arc.rate + D)*strength v
  let q := Real.exp (x+ε/2)
  let z := Real.exp (x+ε)
  have hq : 0 < q := Real.exp_pos _
  have hqz : q < z := Real.exp_lt_exp.mpr (by linarith)
  have hz := hq.trans hqz
  obtain ⟨B,hB⟩ := above_one hD (Real.one_lt_exp_iff.mpr (half_pos he))
  have hB0 : 1 ≤ B := by
    by_contra! ht
    rw [show B = 0 by omega,range_zero,sum_empty] at hB
    linarith
  have h₀ := tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0) (α:=ℝ)
  have hp := lower_pos D (strength v) (by decide : 1 ≤ 1)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_near B,
    ((tendsto_const_nhds (x:=(B:ℝ)*C)).div_atTop h₀).eventually
      (gt_mem_nhds (sub_pos.mpr hqz : 0 < z - q)),
    ((tendsto_const_nhds (x:=(B:ℝ))).div_atTop h₀).eventually
      (gt_mem_nhds (mul_pos hz hp))] with L hL hl h₁ h₂
  intro n hn
  have hstep : slow (partZ v L) (C/L^3) (n+1) :=
    fun i hi => hs L i (by simpa using hL) ((Nat.cast_le.mpr hi).trans hn)
  refine Arc.control hv hL hD hC hn hstep hl hB0 hq hqz ?_ h₂.le ?_
  · rw [← mul_div_assoc]
    exact h₁.le
  unfold q x
  simp_rw [Arc.cancel]
  exact hB

end Bulk.Arc
