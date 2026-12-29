module

public import Bulk.ArcBound

/-! # Cyclic time distances with their full finite-volume coefficients -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bath
open MeasureTheory Set Filter Topology Fugacity
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {k j m n i B : ℕ} {L T h I D x y ε η q z : ℝ}
open Finset


def atHeat (L : ℝ) (j : ℕ) : ℝ := if j=0 then 0 else torus L j

lemma heat_nn (L : ℝ) (k : ℕ) : 0 ≤ atHeat L k := by unfold atHeat;split;exact le_rfl;exact torus_nn _ _

lemma limit_heat (j : ℕ) : Tendsto (fun L => atHeat L j) atTop (𝓝 (vacuum j)) := by
  by_cases hj : j=0
  · subst j
    have hv : vacuum 0 = 0 := by simp [vacuum,Real.zero_rpow (by norm_num : -(3/2:ℝ) ≠ 0)]
    simp only [atHeat,ite_true,hv]
    exact tendsto_const_nhds
  simpa [atHeat,hj] using (torus_lim (k:=j) (by omega))

def foldAt (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, f j * f (k-j)

def cost (f : ℕ → ℝ) (k : ℕ) := foldAt f k / vacuum k

lemma lim_cost (k : ℕ) :
    Tendsto (fun L => cost (atHeat L) k) atTop (𝓝 (cost vacuum k)) := by
  unfold cost foldAt
  exact (tendsto_finsetSum _ fun i _ => (limit_heat i).mul (limit_heat _)).div_const _

lemma cost_nn (L : ℝ) (k : ℕ) : 0 ≤ cost (atHeat L) k :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (heat_nn _ _) (heat_nn _ _)) (Arc.vac_nn _)

def fee (L I : ℝ) (a b : Fin k) :=
  atHeat L (b-a).val * atHeat L (k-(b-a).val) / vacuum k * I

lemma fee_nn (hI : 0 ≤ I) (L : ℝ) (a b : Fin k) : 0 ≤ fee L I a b :=
  mul_nonneg (div_nonneg (mul_nonneg (heat_nn _ _) (heat_nn _ _)) (Arc.vac_nn _)) hI

lemma row (L I : ℝ) (a : Fin k) : ∑ b, fee L I a b = cost (atHeat L) k * I := by
  letI : NeZero k := ⟨by have := a.isLt;omega⟩
  unfold fee cost foldAt
  rw [← Finset.sum_mul,← Finset.sum_div]
  have h := Equiv.sum_comp (Equiv.subRight a) fun z => atHeat L z.val * atHeat L (k-z.val)
  rw [Fin.sum_univ_eq_sum_range (f:=fun i => atHeat L i * atHeat L (k-i))] at h
  exact congrArg (fun c => c / vacuum k * I) h

end Bulk.Bath
