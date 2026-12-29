module

public import Bulk.LocalClip
public import Bulk.Continuum

/-! # Uniform charge bound in the quadratic form domain -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal

open FieldBound
variable {v : Space → ℝ≥0∞} {A L : ℝ} {m n : ℕ}
  {f : (Fin n → Space) → ℝ}

lemma clip_integral (hv : Measurable v) (ha : 0 ≤ A) (hf : IsNice L f) (hL : 0 < L)
    (m : ℕ) (i : Fin n) (Z : Fin n → Space) :
    (∫ X in cells _ L, clip v L A m i (X+Z) * f X ^ 2) ≤
      2 * (∫ X in cells _ L, clip v L A m i X * f X ^ 2) +
      2 * A * (∫ X in cells _ L, (f (X+Z) - f X)^2) := by
  let U := fun X => clip v L A m i (X+Z)
  have hm : Measurable U := (clip_meas hv L A m i).comp (measurable_id.add_const _)
  have hb (X) : |U X| ≤ A := clip_abs ha i _
  have hp : IsPeriodic L (fun X => clip v L A m i X * f X ^ 2) := fun X u => by
    simp only [clip_periodic v L A m i X u,hf.periodic X u]
  rw [← setIntegral_translate hL hp Z,← integral_const_mul,← integral_const_mul]
  have h₁ := (((hf.translate Z).sq.integrableOn_mul hL hm hb).const_mul (2:ℝ))
  have h₂ := (inc_int hf hL Z).const_mul (2*A)
  rw [← integral_add h₁ h₂]
  exact integral_mono (hf.sq.integrableOn_mul hL hm hb) (h₁.add h₂)
    (fun X => clip_error ha i X Z)

def spent (v : Space → ℝ≥0∞) (L A : ℝ) (m : ℕ) (X : Fin n → Space) (z : Space) : ℝ :=
  ∑ i, clip v L A m i (X + Pi.single i z)

theorem spatial (hv : Measurable v) (ha : 0 ≤ A) (hf : IsNice L f) (hL : 0 < L)
    (m : ℕ) {z : Space} (hz : A * ‖z‖^2 ≤ 1) :
    (∫ X in cells _ L, spent v L A m X z * f X ^ 2) ≤ 4 * formEnergy L (energy v L m) f := by
  have h₁ (i : Fin n) : IntegrableOn (fun X => clip v L A m i (X+Pi.single i z) * f X ^ 2)
      (cells _ L) := hf.sq.integrableOn_mul hL ((clip_meas hv L A m i).comp
        (measurable_id.add_const _)) (fun X => clip_abs ha i _)
  have h₂ (i : Fin n) : IntegrableOn (fun X => clip v L A m i X * f X ^ 2) (cells _ L) :=
    hf.sq.integrableOn_mul hL (clip_meas hv L A m i) (clip_abs ha i)
  have hg := hf.integrableOn_gradSq hL
  have hp : 0 ≤ ∫ X in cells _ L, gradSq f X := integral_nonneg fun X => gradSq_nonneg _ _
  simp only [spent,sum_mul]
  rw [integral_finsetSum _ (fun i _ => h₁ i)]
  refine (sum_le_sum (fun i _ => clip_integral hv ha hf hL m i (Pi.single i z))).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have ht : 2 * A * (∑ i : Fin n, ∫ X in cells _ L, (f (X+Pi.single i z) - f X)^2) ≤
      4 * (∫ X in cells _ L, gradSq f X) := by
    refine (mul_le_mul_of_nonneg_left (summed hf hL z) (by positivity : 0 ≤ 2*A)).trans ?_
    linarith only [hp,mul_le_mul_of_nonneg_left hz hp]
  refine (add_le_add le_rfl ht).trans ?_
  rw [← integral_finsetSum _ (fun i _ => h₂ i),← integral_const_mul,
    ← integral_const_mul,← integral_add ((integrable_finsetSum _ fun i _ => h₂ i).const_mul _)
      (hg.const_mul _),formEnergy,← integral_const_mul]
  obtain ⟨B,hB⟩ := (Slab.isPotential_energy (n:=n) hv L m).bounded
  refine integral_mono (((integrable_finsetSum _ fun i _ => h₂ i).const_mul _).add (hg.const_mul _))
    ((hf.integrableOn_energy hL (Slab.isPotential_energy hv L m).measurable hB).const_mul _) ?_
  intro X
  simp only [← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right (clip_sum v L A m X) (sq_nonneg (f X))]

end Bulk.Local
