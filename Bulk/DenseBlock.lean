module

public import Bulk.DensePolynomial
public import Bulk.DenseRate
public import Bulk.ColdTrace

/-! # A whole cycle with averaged, possibly strong, internal interactions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

open Filter Topology

variable {k z₀ : ℕ} {z : ℝ}

lemma cycle_nn (hρ : 0 < ρ) (hT : 0 < T) (hk : 1 ≤ k) : 0 ≤ Soft.cycleCost ρ T k := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  unfold Soft.cycleCost
  positivity

lemma grid (hv : IsRepulsive v) (hT : 0 < T) (hρ : 0 < ρ) (hk : 1 ≤ k) (hs : strength v ≤ 16/ρ)
    (hc : (k:ℝ) * selfCost v k * thermal (max T 1) ≤ 1)
    (hL : 0 < L) (hbox : 1 ≤ L) (m j : ℕ) (hkn : k ≤ n) (hn : (n:ℝ) ≤ 8*ρ*L^3) :
    torusPart v L T m j (n-k) ≤ ENNReal.ofReal (Soft.cycleCost ρ T k) * torusPart v L T m j n := by
  have ht := thermal_pos hT
  let r := 8*ρ/thermal T
  have hr : 0 < r := by unfold r; positivity
  have hx : (n:ℝ) ≤ r*thermal T*L^3 := by rwa [show r*thermal T = 8*ρ by unfold r;field_simp]
  have h1 := return_bound hv hr hL hT (thermal_pos (show 0 < max T 1 from lt_max_of_lt_left hT)).le
    (fun _ hi => Cold.cap hbox hT hi) m j n k hkn hx
  have h2 := (Finset.single_le_sum (f := fun i => ENNReal.ofReal (weightCap v r T (thermal (max T 1)) i) *
    torusPart v L T m j (n-i)) (fun _ _ => zero_le) (Finset.mem_Icc.mpr ⟨hk,le_rfl⟩)).trans h1
  have h3 : 1 ≤ ENNReal.ofReal (Soft.cycleCost ρ T k) * ENNReal.ofReal (weightCap v r T (thermal (max T 1)) k) := by
    rw [← ENNReal.ofReal_mul (cycle_nn hρ hT hk),ENNReal.one_le_ofReal]
    exact compensate hT hρ hk hs hc
  refine le_trans ?_ (mul_le_mul_right h2 _)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left' h3

lemma block (hv : IsRepulsive v) (hT : 0 < T) (hL : 0 < L) (hbox : 1 ≤ L)
    (hu : 0 < u) (htu : T ≤ u) (ht : thermal (max T 1) ≤ u)
    (hz : 1 ≤ z) (hb : 10321920*u^7 ≤ z) (hb' : traceUnit^2 * 4096 * u ≤ z)
    (hs : strength v ≤ 16/z^4) (hk : 1 ≤ k) (hkz : (k:ℝ) ≤ z) (m : ℕ)
    (hkn : k ≤ n) (hn : (n:ℝ) ≤ 8*z^4*L^3) :
    fieldTrace v L T m (n-k) 0 ≤ Real.exp (131/T*k + z/T) * fieldTrace v L T m n 0 := by
  have hρ : 0 < z^4 := by have := one_pos.trans_le hz;positivity
  have hc := self_le hu (lt_max_of_lt_left hT) ht hz hk hkz hs hb'
  have hg (k : ℕ) : Tendsto (Slab.gridTrace L (1 / T) (energy v L m (ι := Fin k)))
      atTop (𝓝 (fieldTrace v L T m k 0)) := by
    rw [Insertion.fieldTrace_zero]
    exact Slab.tendsto_gridTrace hL (Slab.isPotential_energy hv.measurable L m) (Limit.energy_nonneg _ _ _)
      (one_div_pos.mpr hT)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cost hu hT htu hz hb hk hkz)
    (Soft.canonical_pos hv.measurable hL hT m n).le)
  refine le_of_tendsto_of_tendsto' (hg (n-k)) ((hg n).const_mul _) fun j => ?_
  have h := grid hv hT hρ hk hs hc hL hbox m j hkn hn
  rw [Soft.torusPart_eq hv.measurable hL hT,Soft.torusPart_eq hv.measurable hL hT,
    ← ENNReal.ofReal_mul (cycle_nn hρ hT hk)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (cycle_nn hρ hT hk)
    (Slab.gridTrace_energy_pos hv.measurable hL hT m j).le)).mp h

end Bulk.Dense
