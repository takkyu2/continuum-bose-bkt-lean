module

public import Bulk.Continuum
public import Bulk.LegsBasic

/-! # The vacuum and a lower bound from insertion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal


open Filter Topology
variable {v : Space → ℝ≥0∞} {L T u ρ : ℝ} {m n : ℕ}

lemma empty_trace (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m : ℕ) :
    fieldTrace v L T m 0 0 = 1 := by
  rw [Insertion.fieldTrace_zero]
  have hg := Slab.tendsto_gridTrace hL (Slab.isPotential_energy (n:=0) hv L m)
    (Limit.energy_nonneg _ _ _) (one_div_pos.mpr hT)
  have he (j) : Slab.gridTrace L (1/T) (energy v L m (ι:=Fin 0)) j = 1 := by
    have ht := Soft.torusPart_eq hv hL hT m j 0
    rw [torusPart, part_zero] at ht
    exact ENNReal.ofReal_eq_one.mp ht.symm
  exact tendsto_nhds_unique hg (tendsto_const_nhds.congr (fun j => (he j).symm))

lemma vacuum_bound (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    (hu : 0 < u) (hρ : 0 < ρ) (hL₁ : 1 ≤ L) (hn : (n:ℝ) ≤ 4 * ρ * L ^ 3)
    (hi : ∀ i ≤ n, fieldTrace v L T m (n - i) 0 ≤
      Real.exp (1 * u / T * i + 1 * u / T * ρ) * fieldTrace v L T m n 0) :
    1 ≤ Real.exp (5 * (u / T * (ρ * L^3))) * fieldTrace v L T m n 0 := by
  have e := hi n le_rfl
  rw [Nat.sub_self,empty_trace hv hL hT] at e
  refine e.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (Soft.canonical_pos hv hL hT m n).le)
  have h1 := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ u/T)
  have h2 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=3) hL₁) (by positivity : 0 ≤ u/T*ρ)
  rw [one_mul]
  linarith only [h1,h2]

end Bulk.Local
