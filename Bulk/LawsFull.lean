module

public import Bulk.LawsConverge

/-! # The limiting ranked sequence has total mass one almost surely -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}
open MeasureTheory
open scoped unitInterval


def massTest (u : ℕ → ℝ) := ∑' i, u i

lemma massTest_ok : Test massTest 1 := by
  refine ⟨zero_le_one,fun h => ⟨tsum_nonneg h.nn,h.mass⟩,?_⟩
  intro f g hf hg
  rw [one_mul,massTest,massTest,← hf.sums.tsum_sub hg.sums,← Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs,gap] using
    norm_tsum_le_tsum_norm (f:=fun i => f i - g i) (by simpa [Real.norm_eq_abs] using hf.diff hg)

lemma full_finite (hk : 0 < k) : uniform k massTest = 1 := by
  letI : NeZero k := ⟨hk.ne'⟩
  have h (τ : Perm (Fin k)) : massTest (ranked τ) = 1 :=
    (sum_finite (mass_nn (orbit τ))).tsum_eq.trans (mass_sum_one _)
  simp only [uniform,h,(Ewens.flat_unit _).const]

lemma full : pdOne massTest = 1 := by
  by_contra he
  have hp := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm he))
  obtain ⟨k,hk,_,h⟩ := choose_size (half_pos hp)
  have he' := h massTest massTest_ok
  rw [full_finite hk] at he'
  linarith

theorem mass_one : ∀ᵐ u ∂joint, (∑' i, rank (sticks u) i) = 1 := by
  have hi := massTest_ok.integrable
  have h₁ (u) : 0 ≤ 1 - observe massTest u := sub_nonneg.mpr (sticks_profile u).sorted.mass
  have h₂ : (∫ u, 1 - observe massTest u ∂joint) = 0 := by
    rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul]
    exact sub_eq_zero.mpr full.symm
  have he := (integral_eq_zero_iff_of_nonneg h₁ ((integrable_const _).sub hi)).mp h₂
  filter_upwards [he] with u hu
  exact (sub_eq_zero.mp hu).symm

end Bulk.PD
