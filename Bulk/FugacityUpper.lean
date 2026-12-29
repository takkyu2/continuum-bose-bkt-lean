module

public import Bulk.FugacitySlope
public import Bulk.FugacitySteps
public import Bulk.FugacitySeries

/-! # A finite return obstruction bounds every consecutive ratio -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fugacity

open Finset Filter Topology Tag LoopBounds AddOne
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T D R I q x z : ℝ} {n m j k i B : ℕ}

lemma cap_now (hv : IsRepulsive v) (hL : 1 ≤ L) (hD : 0 < D) (hi : strength v ≤ 1)
    (hn : ((n+1:ℕ):ℝ) ≤ D*L^3) (hq : 0 < q) (hz : q < z)
    (hb : (B:ℝ) * (cap D / L^3) ≤ z - q)
    (hh : (B:ℝ) / L^3 ≤ z * corrected D (strength v) 1)
    (h : D < ∑ i ∈ range B, corrected D (strength v) (i+1) * q^(i+1)) :
    step (partZ v L) n ≤ z := by
  have hl := one_pos.trans_le hL
  have hp := partZ_pos hv hl
  have hs := regular hv hL hD hi hn
  have hc := cap_pos hD
  by_cases hB : B ≤ n+1
  · by_contra! ht
    have hb' : q + B * (cap D / L^3) ≤ step (partZ v L) n := by linarith
    refine h.not_ge ((le_trans (sum_le_sum ?_) (obstruction hv hL hD hn hB)).trans
      ((div_le_iff₀ (by positivity)).mpr hn))
    intro i h'
    exact mul_le_mul_of_nonneg_left (backwards hp hq.le (by positivity) hs hB hb' (mem_range.mp h'))
      (corrected_pos (Nat.succ_pos i)).le
  · have ht := obstruction hv hL hD hn (by omega : 1 ≤ n+1)
    simp only [sum_range_one,Nat.zero_add,Nat.sub_zero] at ht
    rw [← mul_le_mul_iff_right₀ (corrected_pos (D:=D) (I:=strength v) (by decide : 1 ≤ 1)),
        mul_comm _ z]
    exact ht.trans ((div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega : n+1 ≤ B))
      (by positivity)).trans hh)

lemma choose_obstacle (hD : 0 < D) (hz : 0 < z)
    (h : D < ∑ i ∈ range B, vacuum (i+1) * z^(i+1)) :
    ∃ q δ : ℝ, 0 < q ∧ q < z ∧ 0 < δ ∧ δ ≤ 1 ∧
    ∀ I : ℝ, 0 ≤ I → I ≤ δ →
      vacuum 1/2 ≤ corrected D I 1 ∧
      D < ∑ i ∈ range B, corrected D I (i+1) * q^(i+1) := by
  have hc : Continuous fun q : ℝ => ∑ i ∈ range B, vacuum (i+1) * q^(i+1) := by fun_prop
  obtain ⟨q,hq,hq',h'⟩ := ((show ∀ᶠ q in 𝓝[<] z, 0 < q from
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hz)).and
    ((show ∀ᶠ q in 𝓝[<] z, q < z from self_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds
      (hc.continuousAt.eventually (lt_mem_nhds h))))).exists
  have ha : Continuous fun I : ℝ => corrected D I 1 := by unfold corrected; fun_prop
  have he : Continuous fun I : ℝ => ∑ i ∈ range B, corrected D I (i+1) * q^(i+1) := by
    unfold corrected; fun_prop
  have h0 : D < ∑ i ∈ range B, corrected D 0 (i+1) * q^(i+1) := by
    simpa [corrected] using h'
  have h1 : vacuum 1 / 2 < corrected D 0 1 := by
    simpa [corrected] using half_lt_self (vacuum_pos (by decide : 1 ≤ 1))
  obtain ⟨δ,hδ,hg⟩ := Metric.eventually_nhds_iff.mp ((ha.continuousAt.eventually
    (lt_mem_nhds h1)).and (he.continuousAt.eventually (lt_mem_nhds h0)))
  refine ⟨q,min 1 (δ/2),hq,hq',by positivity,min_le_left _ _,fun I hI hi => ?_⟩
  have g := hg (show dist I 0 < δ by
    rw [Real.dist_0_eq_abs,abs_of_nonneg hI]; exact (le_min_iff.mp hi).2.trans_lt (half_lt_self hδ))
  exact ⟨g.1.le,g.2⟩

theorem cap_all (hD : 0 < D) (hz : 0 < z)
    (h : ∃ B : ℕ, D < ∑ i ∈ range B, vacuum (i+1) * z^(i+1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (v : Space → ℝ≥0∞) (n : ℕ), IsRepulsive v → strength v ≤ δ →
        ((n+1:ℕ):ℝ) ≤ D*L^3 → step (partZ v L) n ≤ z := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨q,δ,hq,hqz,hδ,hd,ha⟩ := choose_obstacle hD hz hB
  have hh := (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0) (α:=ℝ))
  have hv := vacuum_pos (by decide : 1 ≤ 1)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    ((tendsto_const_nhds (x:=(B:ℝ)*cap D)).div_atTop hh).eventually
      (gt_mem_nhds (sub_pos.mpr hqz : 0 < z - q)),
    ((tendsto_const_nhds (x:=(B:ℝ))).div_atTop hh).eventually (gt_mem_nhds
      (by positivity : 0 < z * (vacuum 1 / 2)))] with L hL h₁ h₂
  intro v n h hi hn
  obtain ⟨hc,hs⟩ := ha _ (strength_nn v) hi
  refine cap_now h hL hD (hi.trans hd) hn hq hqz ?_
    (h₂.le.trans (mul_le_mul_of_nonneg_left hc hz.le)) hs
  rw [← mul_div_assoc]
  exact h₁.le

end Bulk.Fugacity
