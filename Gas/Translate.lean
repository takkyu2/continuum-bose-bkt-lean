module

public import Gas.Freq

/-!
# A translation-invariant obstruction has vanishing probability

Apply a uniform test to the law obtained by conditioning on the
obstruction and then translating the mask by a uniform amount.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped ENNReal

namespace BoseGas2D.Gas.Sparse

open Planar

variable {n : ℕ} [NeZero n] {p δ : ℝ} {μ : Measure (Mask n)} [IsProbabilityMeasure μ]

def mix (μ : Measure (Mask n)) (B : Set (Mask n)) : Measure (Mask n) :=
  ENNReal.ofReal (n * μ.real B)⁻¹ • ∑ x : ZMod n, (μ.restrict B).map (shift x)

theorem mix_prob {B : Set (Mask n)} (hB : 0 < μ.real B) :
    IsProbabilityMeasure (mix μ B) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have he : ∀ x : ZMod n, Measurable (shift x) := fun _ => measurable_of_finite _
  refine ⟨?_⟩
  simp only [mix, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul,
    Measure.map_apply (he _) MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ,
    sum_const, nsmul_eq_mul, card_univ, ZMod.card]
  have h : ENNReal.ofReal (n * μ.real B) = (n:ℝ≥0∞) * μ B := by
    rw [ENNReal.ofReal_mul hn.le, ENNReal.ofReal_natCast, ofReal_measureReal]
  rw [← h, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

theorem mix_mean (μ : Measure (Mask n)) [IsProbabilityMeasure μ] (B : Set (Mask n))
    (f : Mask n → ℝ) :
    ∫ m, f m ∂mix μ B =
      (n * μ.real B)⁻¹ * ∑ x : ZMod n, ∫ m in B, f (shift x m) ∂μ := by
  have he : ∀ x : ZMod n, Measurable (shift x) := fun _ => measurable_of_finite _
  rw [mix, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_finsetSum_measure (fun _ _ => Integrable.of_finite)]
  refine congrArg (_ * ·) (sum_congr rfl fun x _ => ?_)
  exact integral_map (he x).aemeasurable (measurable_of_finite f).aestronglyMeasurable

theorem mix_bound {B : Set (Mask n)} (hB : 0 < μ.real B)
    (h : ∀ S : Finset (Edge n), ∫ m in B, freq S m ∂μ ≤ μ.real B * p ^ S.card) :
    ErasureBound p (mix μ B) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  intro S
  let A := {m : Mask n | ∀ e ∈ S, m e = true}
  have he : monomial S = A.indicator (fun _ => (1:ℝ)) := by
    funext m
    rw [monomial_eq]
    split_ifs with h
    · rw [Set.indicator_of_mem (by exact h)]
    · rw [Set.indicator_of_notMem (by exact h)]
  have hi := mix_mean μ B (monomial S)
  rw [he, integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_one,
    ← he] at hi
  change (mix μ B).real A ≤ _
  rw [hi, inv_mul_le_iff₀ (by positivity)]
  have hu := h S
  unfold freq at hu
  rw [integral_div, integral_finsetSum _ fun _ _ => Integrable.of_finite,
    div_le_iff₀ hn] at hu
  simpa only [mono_copy, mul_left_comm, mul_comm, mul_assoc] using hu

theorem amplify (hp : 0 < p) (hp1 : p ≤ 1) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, ∀ [NeZero n], n₀ ≤ n →
      ∀ (μ : Measure (Mask n)) [IsProbabilityMeasure μ], ErasureBound p μ →
      ∀ B : Set (Mask n), δ ≤ μ.real B →
      ∃ ν : Measure (Mask n), IsProbabilityMeasure ν ∧ ErasureBound (4*p) ν ∧
        ∀ᵐ m ∂ν, ∃ x m', m' ∈ B ∧ m = shift x m' := by
  obtain ⟨n₀,h⟩ := freq_bound hp hp1 hδ
  refine ⟨n₀,fun n _ hn μ _ hμ B hB => ?_⟩
  have hb := hδ.trans_le hB
  refine ⟨mix μ B, mix_prob hb, mix_bound hb (h n hn μ hμ B hB), ?_⟩
  have he : ∀ x : ZMod n, Measurable (shift x) := fun _ => measurable_of_finite _
  rw [ae_iff, mix, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun x _ => ?_)
  rw [Measure.map_apply (he _) (Set.toFinite _).measurableSet,
    Measure.restrict_apply (Set.toFinite _).measurableSet]
  refine measure_mono_null (t := ∅) ?_ measure_empty
  rintro m ⟨hbad,hm⟩
  exact hbad ⟨x,m,hm,rfl⟩

end BoseGas2D.Gas.Sparse
