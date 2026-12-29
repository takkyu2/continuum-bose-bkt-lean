module

public import Bulk.BathBound
public import Bulk.FugacityPhysical

/-! # Chemical potential relative to the ideal gas at arbitrary temperature -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bath
open MeasureTheory Filter Topology Fugacity
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {k j m n i B : ℕ} {L T h I D x y ε η q z : ℝ}
open Finset


theorem chemical {v : Space → ℝ≥0∞} (hv : IsRepulsive v)
    {d T : ℝ} (hd : 0 < d) (hT : 0 < T) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ (∑' i : ℕ, vacuum (i+1)*z^(i+1)) = min (d/(Real.sqrt T)^3) critical ∧
    ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → ((n+1:ℕ):ℝ) ≤ d*L^3 →
      let Z := fun j => (partitionFunction v L T j 0).re
      0 < Z n ∧ 0 < Z (n+1) ∧ T*Real.log (Z n/Z (n+1)) ≤ T*Real.log z + 2*d*strength v + ε := by
  let b := Real.sqrt T
  have hb : 0 < b := Real.sqrt_pos.mpr hT
  have hb2 : b^2 = T := Real.sq_sqrt hT.le
  let D := d/b^3
  have hD : 0 < D := by unfold D;positivity
  obtain ⟨z,hz,h1,hr⟩ := solve hD
  refine ⟨z,hz,h1,hr,fun ε he => ?_⟩
  have hw := Normal.scaled_legal hv hb
  have hcap := ideal_cap hw hD (div_pos he hT) hz h1 hr
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp hcap
  refine ⟨max 1 (Q/b),le_max_left _ _,fun L n hL hn => ?_⟩
  obtain ⟨hl,hr⟩ := max_le_iff.mp hL
  have hL' := one_pos.trans_le hl
  have hbound : ((n+1:ℕ):ℝ) ≤ D*(b*L)^3 := by
    rwa [show D*(b*L)^3 = d*L^3 by unfold D;field_simp]
  have hc := hQ (b*L) ((div_le_iff₀' hb).mp hr) n hbound
  rw [Normal.mass hv hb] at hc
  have hp := Tag.partition_pos hv hL' hT
  refine ⟨hp n,hp (n+1),?_⟩
  rw [← sample_ratio hv hL' hT n]
  have hz' : 0 < (sample v L T n).ratio := by
    rw [sample_ratio hv hL' hT]
    exact div_pos (hp n) (hp (n+1))
  have hm := Real.log_le_log hz' hc
  rw [Real.log_mul hz.ne' (Real.exp_pos _).ne',Real.log_exp] at hm
  refine (mul_le_mul_of_nonneg_left hm hT.le).trans_eq ?_
  unfold D
  rw [← hb2]
  field_simp
  <;> ring

end Bulk.Bath
