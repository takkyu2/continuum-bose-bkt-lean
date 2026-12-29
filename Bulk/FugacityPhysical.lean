module

public import Bulk.FugacityScale

/-! # Thermal-scale activity and ordered limits for cycle lengths -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fugacity

open Filter Topology Finset Tag AddOne
open scoped ENNReal
variable {x z q D : ℝ}

lemma saturated (hz : 0 < z) (h1 : z ≤ 1)
    (he : series z = min x critical) : z = 1 ↔ critical ≤ x := by
  constructor
  · intro h
    rw [h,at_one] at he
    exact he.le.trans (min_le_left _ _)
  · intro h
    rw [min_eq_right h] at he
    exact h1.eq_or_lt.resolve_right (fun h' => by
      have hh := strict hz.le h' le_rfl
      rw [he,at_one] at hh
      exact hh.false)

theorem activity {x : ℝ} (hx : 0 < x) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ (z = 1 ↔ critical ≤ x) ∧
    (∑' i : ℕ, vacuum (i+1) * z^(i+1)) = min x critical ∧
    ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧
    ∀ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ), IsRepulsive v → 0 < T →
      K ≤ Real.sqrt T*L → ((n+1:ℕ):ℝ) / L^3 * strength v ^3 ≤ δ →
      |((n+1:ℕ):ℝ) / (Real.sqrt T*L)^3 - x| ≤ δ →
      let Z := fun k => (partitionFunction v L T k 0).re
      |Z n / Z (n+1) - z| ≤ ε ∧ |Real.log (Z n / Z (n+1)) - Real.log z| ≤ ε ∧
      ∑ i ∈ Finset.range B, |tagMean v L T n (fun j => if j = i+1 then 1 else 0) -
          vacuum (i+1) * z^(i+1)/x| ≤ ε := by
  obtain ⟨z,hz,h1,he⟩ := solve hx
  refine ⟨z,hz,h1,saturated hz h1 he,he,fun ε hε B => ?_⟩
  have ht := activity_lim hx hz h1 he
  have hh := (Metric.tendsto_nhds.mp ht ε hε).and
    ((Metric.tendsto_nhds.mp (ht.log hz.ne') ε hε).and
      ((finite_lim hx hz h1 he B).eventually_le_const hε))
  obtain ⟨δ,K,hδ,hK,h⟩ := physical hx hh
  refine ⟨δ,K,hδ,hK,fun v L T n hv hT hl hi hd => ?_⟩
  have hL := pos_of_mul_pos_right ((one_pos.trans_le hK).trans_le hl) (Real.sqrt_nonneg _)
  obtain ⟨h₁,h₂,h₃⟩ := h v L T n hv hT hl hi hd
  rw [Real.dist_eq,sample_ratio hv hL hT] at h₁ h₂
  refine ⟨h₁.le,h₂.le,le_trans (le_of_eq ?_) h₃⟩
  refine sum_congr rfl fun i _ => ?_
  rw [Trial.prob,len,sample_tag hv hL hT]
  rfl

theorem cycle_tail {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    ∃ B₀ : ℕ, ∀ B ≥ B₀, ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧
    ∀ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ), IsRepulsive v → 0 < T →
      K ≤ Real.sqrt T*L → ((n+1:ℕ):ℝ) / L^3 * strength v ^3 ≤ δ →
      |((n+1:ℕ):ℝ) / (Real.sqrt T*L)^3 - x| ≤ δ →
      |tagMean v L T n (fun k => if B < k then 1 else 0) - (1-min x critical/x)| ≤ ε := by
  obtain ⟨z,hz,h1,he⟩ := solve hx
  obtain ⟨B₀,h₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp
    (escaped hx hz h1 he) _ (half_pos hε))
  refine ⟨B₀,fun B hB => ?_⟩
  have hl := Metric.tendsto_nhds.mp (over_lim hx hz h1 he B) _ (half_pos hε)
  obtain ⟨δ,K,hδ,hK,h⟩ := physical hx hl
  refine ⟨δ,K,hδ,hK,fun v L T n hv hT hl hi hd => ?_⟩
  have hL := pos_of_mul_pos_right ((one_pos.trans_le hK).trans_le hl) (Real.sqrt_nonneg _)
  have hh := h v L T n hv hT hl hi hd
  rw [beyond,sample_tag hv hL hT] at hh
  rw [← Real.dist_eq]
  exact (dist_triangle _ _ _).trans ((add_le_add hh.le (h₀ B hB).le).trans_eq (add_halves _))

end Bulk.Fugacity
