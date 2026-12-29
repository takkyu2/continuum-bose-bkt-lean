module

public import Bulk.FieldBoundTools
public import Bulk.PeierlsSmall

/-! # Energy paid by translating a single particle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local



open MeasureTheory Finset Classical
open scoped ENNReal

open FieldBound
variable {L : ℝ} {n : ℕ} {f : (Fin n → Space) → ℝ}

lemma unit_square (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ t in Set.Ioc (0:ℝ) 1, g t) ^ 2 ≤ ∫ t in Set.Ioc (0:ℝ) 1, (g t)^2 := by
  let a := ∫ t in Set.Ioc (0:ℝ) 1, g t
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  have hi : Integrable g μ := hg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hs : Integrable (fun t => (g t)^2) μ :=
    (hg.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h := integral_mono ((hi.const_mul (2*a)).sub (integrable_const (a^2))) hs
    (fun t => by simp only [Pi.sub_apply]; nlinarith [sq_nonneg (g t - a)])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul] at h
  have hm : ∫ _t, a^2 ∂μ = a^2 := by simp [μ]
  rw [hm] at h
  change a^2 ≤ _
  refine le_trans ?_ h
  change a^2 ≤ 2*a*a - a^2
  linarith

def along (f : (Fin n → Space) → ℝ) (Z X : Fin n → Space) : ℝ := fderiv ℝ f X Z

lemma along_cont (hf : IsNice L f) (Z : Fin n → Space) : Continuous (along f Z) :=
  (hf.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma segment (hf : IsNice L f) (Z X : Fin n → Space) :
    (f (X+Z) - f X)^2 ≤ ∫ t in Set.Ioc (0:ℝ) 1, (along f Z (X + t • Z))^2 := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => f (X+s • Z)) (along f Z (X+t • Z)) t := by
    have hs : HasDerivAt (fun s : ℝ => X+s • Z) Z t := by
      simpa using (((hasDerivAt_id' t).smul_const Z).const_add X)
    exact (hf.differentiable _).hasFDerivAt.comp_hasDerivAt t hs
  have hc : Continuous (fun t : ℝ => along f Z (X + t • Z)) := (along_cont hf Z).comp (by fun_prop)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable (0:ℝ) 1)
  rw [intervalIntegral.integral_of_le zero_le_one,one_smul,zero_smul,add_zero] at he
  rw [← he]
  exact unit_square _ hc

lemma paired (f : (Fin n → Space) → ℝ) (z : Space) (X : Fin n → Space) :
    ∑ i, (along f (Pi.single i z) X)^2 ≤ gradSq f X * ‖z‖^2 := by
  rw [gradSq,sum_mul]
  refine sum_le_sum fun i _ => ?_
  have he : along f (Pi.single i z) X =
      ∑ k : Fin 3, fderiv ℝ f X (Pi.single i (EuclideanSpace.single k 1)) * z k := by
    rw [along,Peierls.fderiv_apply_eq,sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [he,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

end Bulk.Local
