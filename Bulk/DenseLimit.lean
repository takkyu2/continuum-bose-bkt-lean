module

public import Bulk.DenseBounds
public import Bulk.DensePhysical
public import Bulk.LimitLower

/-! # The canonical comparison after removing the cutoff -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

open Filter Topology

variable [ThermalWindow]

theorem limit (hw : 0 < ω) :
    ∃ a H α D : ℝ, 0 < a ∧ 0 < H ∧ 0 < α ∧ α ≤ 1/8 ∧ 0 < D ∧
    ∀ ρ T : ℝ, D ≤ ρ → IsLow ρ T →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n i : ℕ) (v : Space → ℝ≥0∞), IsRepulsive v →
      (∃ m₀ : ℕ, ∀ m ≥ m₀, KernelTest v ρ ω m) → L₀ ≤ L →
      ρ*L^3/2 ≤ n → (n:ℝ) ≤ 2*ρ*L^3 → H*ρ ≤ i → (i:ℝ) ≤ α*ρ*L^3 →
      let Z := fun j => (partitionFunction v L T j 0).re
      Z n ≤ Real.exp (-a * (energyUnit/T) * i) * Z (n-i) ∧
      Z (n-i) ≤ Real.exp (2 * (energyUnit/T) * i) * Z n := by
  letI : Regime := narrow hw
  obtain ⟨a,H,α,ε,ha,hH,hα,hα',hε,h⟩ := bounds
  refine ⟨a,H,α,2/ε,ha,hH,hα,hα',by positivity,fun ρ T hρ hT => ?_⟩
  have hr := lt_of_lt_of_le (by positivity) hρ
  have hε' : 1/ρ < ε := (div_lt_iff₀' hr).mpr (by linarith [(div_le_iff₀' hε).mp hρ])
  obtain ⟨L₀,hL₀,h⟩ := h ρ T hr hε' hT
  refine ⟨L₀,hL₀,fun L n i v hv he hL hn hn' hi hi' => ?_⟩
  obtain ⟨m₀,hm⟩ := he
  have hh := LimitLower.tendsto_fieldTrace hv.measurable (hL₀.trans_le hL) hT.1
  constructor
  · refine le_of_tendsto_of_tendsto (hh n) ((hh (n-i)).const_mul _) ?_
    filter_upwards [eventually_ge_atTop m₀] with m h₀
    exact (h L m n i (narrowGas hw (hm m h₀)) hL hn hn' hi hi').1
  · refine le_of_tendsto_of_tendsto (hh (n-i)) ((hh n).const_mul _) ?_
    filter_upwards [eventually_ge_atTop m₀] with m h₀
    exact (h L m n i (narrowGas hw (hm m h₀)) hL hn hn' hi hi').2

end Bulk.Dense
