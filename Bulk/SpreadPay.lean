module

public import Bulk.SpreadSeed

/-! # Charging a translation with an arbitrarily small relative loss -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Spread

open MeasureTheory Finset Classical Metric
open scoped ENNReal
open FieldBound Local

variable {n m : ℕ} {A L r d M : ℝ} {v : Space → ℝ≥0∞}

lemma shift_error {a b t : ℝ} (ht : 0 < t) :
    a ^ 2 ≤ (1 + 1/t) * b ^ 2 + (1+t) * (b-a)^2 := by
  rw [add_mul, one_div, inv_mul_eq_div]
  field_simp
  nlinarith [sq_nonneg (b + t*(b-a))]

lemma single {f : (Fin n → Space) → ℝ} {g : (Fin n → Space) → ℝ}
    (hg : Measurable g) (hp : IsPeriodic L g) (hn : ∀ X, 0 ≤ g X) (hb : ∀ X, g X ≤ A)
    (hf : IsNice L f) (hL : 0 < L) (Z : Fin n → Space) {t : ℝ} (ht : 0 < t) :
    (∫ X in cells _ L, g (X+Z) * f X ^ 2) ≤
      (1 + 1/t) * (∫ X in cells _ L, g X * f X ^ 2) +
      (1+t) * A * (∫ X in cells _ L, (f (X+Z) - f X)^2) := by
  have hm : Measurable fun X => g (X+Z) := hg.comp (measurable_id.add_const _)
  have ha (X) : |g (X+Z)| ≤ A := by rw [abs_of_nonneg (hn _)];exact hb _
  have hp' : IsPeriodic L (fun X => g X * f X ^ 2) := fun X u => by
    simp only [hp X u,hf.periodic X u]
  rw [← setIntegral_translate hL hp' Z,← integral_const_mul,← integral_const_mul]
  have h₁ := (((hf.translate Z).sq.integrableOn_mul hL hm ha).const_mul (1+1/t))
  have h₂ := (inc_int hf hL Z).const_mul ((1+t)*A)
  rw [← integral_add h₁ h₂]
  refine integral_mono (hf.sq.integrableOn_mul hL hm ha) (h₁.add h₂) (fun X => ?_)
  refine (mul_le_mul_of_nonneg_left (shift_error (a := f X) (b := f (X+Z)) ht) (hn _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (hb (X+Z))
    (mul_nonneg (by positivity : 0 ≤ 1+t) (sq_nonneg (f (X+Z)-f X)))]

lemma energy_parts (hv : Measurable v) (hL : 0 < L)
    {f : (Fin n → Space) → ℝ} (hf : IsNice L f) (m : ℕ) :
    formEnergy L (energy v L m) f = (∫ X in cells _ L, gradSq f X) +
      ∫ X in cells _ L, energy v L m X * f X ^ 2 := by
  obtain ⟨B,hB⟩ := (Slab.isPotential_energy (n:=n) hv L m).bounded
  exact integral_add (hf.integrableOn_gradSq hL)
    (hf.sq.integrableOn_mul hL (Slab.isPotential_energy hv L m).measurable hB)

lemma grad_le (hv : Measurable v) (hL : 0 < L)
    {f : (Fin n → Space) → ℝ} (hf : IsNice L f) (m : ℕ) :
    (∫ X in cells _ L, gradSq f X) ≤ formEnergy L (energy v L m) f := by
  rw [energy_parts hv hL hf]
  exact le_add_of_nonneg_right (integral_nonneg fun _ =>
    mul_nonneg (Limit.energy_nonneg _ _ _ _) (sq_nonneg _))

lemma energy_pos (hv : Measurable v) (hL : 0 < L)
    {f : (Fin n → Space) → ℝ} (hf : IsNice L f) (m : ℕ) :
    0 ≤ formEnergy L (energy v L m) f :=
  le_trans (integral_nonneg fun X => gradSq_nonneg _ _) (grad_le hv hL hf m)

end Bulk.Spread
