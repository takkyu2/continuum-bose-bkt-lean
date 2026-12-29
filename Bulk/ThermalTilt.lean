module

public import Bulk.Ideal

/-! # Uniform return weights at the thermal length -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Normal

open MeasureTheory Filter Topology
open BoseGas2D.Gas BoseGas2D.Gas.Disk
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {r t d L : ℝ}

def charge (r : ℝ) (k : ℕ) := (k:ℝ)^2 * (traceUnit^2 / vacuum k) + k * r

lemma charge_nn (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) : 0 ≤ charge r k := by
  have h := vacuum_pos hk
  unfold charge
  positivity

lemma weight (v : Space → ℝ≥0∞) (r : ℝ) (k : ℕ) :
    freeWeight v r 1 k = vacuum k / r * Real.exp (-charge r k * strength v) := by
  rw [freeWeight,Real.sqrt_one,mul_one,selfCost,charge]
  congr 2
  ring

lemma tilt (hr : 0 < r) (h : r < critical) :
    ∃ B : ℕ, ∃ d : ℝ, 0 < d ∧ ∀ v : Space → ℝ≥0∞, strength v ≤ d →
      1 ≤ ∑ k ∈ Finset.Icc 1 B, freeWeight v r 1 k * Real.exp (-d * k) := by
  obtain ⟨B,hB⟩ := finite_vacuum h
  let f := fun d : ℝ => ∑ k ∈ Finset.Icc 1 B, vacuum k / r *
    Real.exp (-charge r k * d) * Real.exp (-d * k)
  have hf : Continuous f := by unfold f; fun_prop
  have hf0 : 1 < f 0 := by
    simpa [f,← Finset.sum_div] using (one_lt_div hr).2 hB
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (hf.continuousAt.eventually (lt_mem_nhds hf0))
  let d := δ/2
  have hd' : 0 < d := by unfold d;positivity
  have ha : dist d 0 < δ := by rw [Real.dist_0_eq_abs,abs_of_pos hd'];unfold d;linarith
  refine ⟨B,d,hd',fun v hv => (hd ha).le.trans (Finset.sum_le_sum fun k hk => ?_)⟩
  have hk' := (Finset.mem_Icc.mp hk).1
  have hm := vacuum_pos hk'
  rw [weight]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by positivity)) (Real.exp_pos _).le
  exact mul_le_mul_of_nonpos_left hv (neg_nonpos.mpr (charge_nn hr hk'))

def unitFactor := (4 * Real.pi) ^ (3/2:ℝ)

lemma unit_pos : 0 < unitFactor := by unfold unitFactor;positivity

lemma cost (v : Space → ℝ≥0∞) (t : ℝ) :
    insertionCost v 1 1 t = unitFactor * t * Real.exp (t * strength v) := by
  simp [insertionCost,unitFactor]

end Bulk.Normal
