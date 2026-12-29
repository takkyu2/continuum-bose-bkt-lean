module

public import Bulk.GapHeat

/-! # The singular endpoint densities sum uniformly on all meshes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gap

open MeasureTheory Set Classical DefectBound
open scoped ENNReal
open Unfold
variable {v : Space → ℝ≥0∞} {L h s t u ζ δ B ρ : ℝ} {m n j : ℕ} {a a' z z' : Space}


def clock (h : ℝ) (i : Fin (j+1)) : ℝ :=
  Fin.cases 0 (fun l => rate (((l:ℕ)+1)*h) (((j:ℝ)-(l:ℕ))*h)) i

lemma clock_nonneg (h : ℝ) (i : Fin (j+1)) : 0 ≤ clock h i := by
  cases i using Fin.cases <;> simp only [clock,Fin.cases_zero,Fin.cases_succ,rate] <;> positivity

lemma steps (hh : 0 < h) (j : ℕ) :
    (∑ i : Fin j, h * (√(((i:ℕ)+1)*h))⁻¹) ≤ 2 * √(j*h) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_add_one]
    have hp : 0 < (j+1:ℝ)*h := by positivity
    have he : h * (√((j+1:ℝ)*h))⁻¹ ≤ 2 * √((j+1:ℝ)*h) - 2 * √(j*h) := by
      rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt hp.le, Real.sq_sqrt (show (0:ℝ) ≤ j*h by positivity),
        sq_nonneg (√((j+1:ℝ)*h) - √(j*h))]
    linarith

lemma rev_time (i : Fin j) (h : ℝ) :
    (((i.rev:ℕ)+1:ℝ)*h) = ((j:ℝ)-(i:ℕ))*h := by
  have he : (i.rev:ℕ)+1+(i:ℕ) = j := by rw [Fin.val_rev]; omega
  have hf : (i.rev:ℝ)+1+(i:ℕ) = j := by exact_mod_cast he
  rw [eq_sub_of_add_eq hf]

lemma sum_clock (hh : 0 < h) (j : ℕ) :
    (∑ i : Fin (j+1), h * clock h i) ≤ 4 * √((j+1:ℝ)*h) := by
  rw [Fin.sum_univ_succ]
  simp only [clock,Fin.cases_zero,Fin.cases_succ,mul_zero,zero_add,rate,mul_add,
    Finset.sum_add_distrib]
  have hr := Equiv.sum_comp Fin.revPerm (fun i : Fin j => h * (√(((i:ℕ)+1)*h))⁻¹)
  simp only [Fin.revPerm_apply,rev_time] at hr
  have hs : √(j*h) ≤ √((j+1:ℝ)*h) := by gcongr; linarith
  linarith [steps hh j]

end Bulk.Gap
