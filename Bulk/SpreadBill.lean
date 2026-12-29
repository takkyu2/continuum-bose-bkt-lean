module

public import Bulk.SpreadRow
public import Bulk.SpreadPay

/-! # Cost of summing one displacement over the labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Spread

open MeasureTheory Finset Classical Metric
open scoped ENNReal
open FieldBound Local

variable {n m : ℕ} {A L r d M : ℝ} {v : Space → ℝ≥0∞}

def bill (L : ℝ) (C : Rows n) (f : (Fin n → Space) → ℝ) :=
  ∑ i : Fin n, ∫ X in cells _ L, C i X * f X ^ 2

variable {C : Rows n} {f : (Fin n → Space) → ℝ}

lemma bill_eq (hu : Safe C L A) (hL : 0 < L) (hf : IsNice L f) :
    bill L C f = ∫ X in cells _ L, (∑ i, C i X) * f X ^ 2 := by
  simp only [bill,sum_mul]
  exact (integral_finsetSum _ (fun i _ =>
    hf.sq.integrableOn_mul hL (hu.meas i) (hu.bdd i))).symm

lemma bill_int (hu : Safe C L A) (hL : 0 < L) (hf : IsNice L f) :
    IntegrableOn (fun X => (∑ i, C i X) * f X ^ 2) (cells _ L) := by
  simp only [sum_mul]
  exact integrable_finsetSum _ (fun i _ =>
    hf.sq.integrableOn_mul hL (hu.meas i) (hu.bdd i))

lemma safe_clip (hv : Measurable v) (ha : 0 ≤ A) (L : ℝ) (n m : ℕ) :
    Safe (clip (n := n) v L A m) L A :=
  ⟨clip_meas hv L A m, clip_periodic v L A m, fun i X => (clip_range ha i X).1,
    fun i X => (clip_range ha i X).2⟩

lemma start (hv : Measurable v) (ha : 0 ≤ A) (hL : 0 < L) (hf : IsNice L f) (m : ℕ) :
    bill L (clip v L A m) f ≤ 2 * formEnergy L (energy v L m) f := by
  have hu := safe_clip hv ha L n m
  rw [bill_eq hu hL hf,energy_parts hv hL hf]
  have hg : 0 ≤ ∫ X in cells _ L, gradSq f X := integral_nonneg fun X => gradSq_nonneg _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hg) zero_le_two)
  rw [← integral_const_mul]
  obtain ⟨B,hB⟩ := (Slab.isPotential_energy (n:=n) hv L m).bounded
  refine integral_mono (bill_int hu hL hf) ((hf.sq.integrableOn_mul hL
    (Slab.isPotential_energy hv L m).measurable hB).const_mul _) fun X => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (clip_sum v L A m X) (sq_nonneg _)

lemma moved (hu : Safe C L A) (ha : 0 ≤ A) (hL : 0 < L) (hf : IsNice L f)
    {t : ℝ} (ht : 0 < t) {z : Space} (hz : ‖z‖ ≤ 2*r) :
    (∑ i : Fin n, ∫ X in cells _ L, C i (X + Pi.single i z) * f X ^ 2) ≤
      (1+1/t)* bill L C f + (1+t)*A*(2*r)^2 * (∫ X in cells _ L, gradSq f X) := by
  refine (sum_le_sum (fun i _ => single (hu.meas i) (hu.per i) (hu.nn i)
    (hu.cap i) hf hL (Pi.single i z) ht)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hg : 0 ≤ ∫ X in cells _ L, gradSq f X := integral_nonneg fun X => gradSq_nonneg _ _
  refine add_le_add le_rfl ?_
  rw [mul_assoc ((1+t)*A),mul_comm ((2*r)^2)]
  refine mul_le_mul_of_nonneg_left ((summed hf hL z).trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz 2) hg

end Bulk.Spread
