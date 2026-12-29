module

public import Bulk.LocalSegment

/-! # Spatially integrated translation error on the torus -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local



open MeasureTheory Finset Classical
open scoped ENNReal

open FieldBound
variable {L : ℝ} {n : ℕ} {f : (Fin n → Space) → ℝ}

lemma along_periodic (hf : IsNice L f) (Z : Fin n → Space) :
    IsPeriodic L (fun X => (along f Z X)^2) :=
  fun X u => by simp only [along,hf.fderiv_periodic X u]

lemma inc_int (hf : IsNice L f) (hL : 0 < L) (Z : Fin n → Space) :
    IntegrableOn (fun X => (f (X+Z) - f X)^2) (cells _ L) :=
  (IsNice.sq (f := fun X => f (X+Z)-f X)
    ⟨(hf.translate Z).contDiff.sub hf.contDiff,fun X u => by
      exact congrArg₂ (· - ·) ((hf.translate Z).periodic X u) (hf.periodic X u)⟩).integrableOn hL

lemma along_int (hf : IsNice L f) (hL : 0 < L) (Z : Fin n → Space) :
    IntegrableOn (fun X => (along f Z X)^2) (cells _ L) := by
  have hc := (along_cont hf Z).pow 2
  obtain ⟨C,hC⟩ := exists_bound hL hc (along_periodic hf Z)
  exact integrableOn_of_bound hL hc.measurable hC

lemma increment (hf : IsNice L f) (hL : 0 < L) (Z : Fin n → Space) :
    ∫ X in cells _ L, (f (X+Z) - f X)^2 ≤ ∫ X in cells _ L, (along f Z X)^2 := by
  let g := fun (X : Fin n → Space) (t : ℝ) => (along f Z (X + t • Z))^2
  let μ := volume.restrict (cells (Fin n) L)
  let ν := volume.restrict (Set.Ioc (0:ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using volume_cells_lt_top (ι := Fin n) hL⟩
  have hi : Integrable (Function.uncurry g) (μ.prod ν) := by
    have hc := (along_cont hf Z).pow 2
    obtain ⟨C,hC⟩ := exists_bound hL hc (along_periodic hf Z)
    have hg : Continuous (Function.uncurry g) := hc.comp (show Continuous (fun p : (Fin n → Space) × ℝ => p.1 + p.2 • Z) from by fun_prop)
    exact Integrable.of_bound hg.aestronglyMeasurable
      C (.of_forall fun _ => hC _)
  refine (integral_mono (inc_int hf hL Z) hi.integral_prod_left
    (fun X => segment hf Z X)).trans_eq ?_
  change (∫ X, ∫ t, g X t ∂ν ∂μ) = _
  rw [integral_integral_swap hi]
  have he (t) : ∫ X, g X t ∂μ = ∫ X, (along f Z X)^2 ∂μ :=
    setIntegral_translate hL (along_periodic hf Z) (t • Z)
  simp_rw [he]
  simp [μ,ν]

theorem summed (hf : IsNice L f) (hL : 0 < L) (z : Space) :
    ∑ i : Fin n, (∫ X in cells _ L, (f (X+Pi.single i z) - f X)^2) ≤
      (∫ X in cells _ L, gradSq f X) * ‖z‖^2 := by
  refine (sum_le_sum (fun i _ => increment hf hL (Pi.single i z))).trans ?_
  rw [← integral_finsetSum _ (fun i _ => along_int hf hL (Pi.single i z)),← integral_mul_const]
  exact integral_mono (integrable_finsetSum _ fun i _ => along_int hf hL _)
    ((hf.integrableOn_gradSq hL).mul_const _) (fun X => paired f z X)

end Bulk.Local
