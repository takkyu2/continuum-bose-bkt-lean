-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for the high-density unit disk project on Lean 4.36.0.
module

public import BoseGas2D.Planar.Currents

/-!
# Masks with flagged vertices

In a part of the configurations some vertices of the grid of cells carry no information. They are
flagged, and nothing is assumed on the erasure of the edges that start there. If flags are rare, the
bounds of Proposition 6.1 hold for the worst laws of the masks at given flags.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas

open Planar (Edge Dir Mask Vertex condVariance currentAffinity supDist)

variable {N : ℕ}

/-- The laws of masks that are sparse on the edges that do not start in the set `F`. -/
structure IsFlagLaw (p : ℝ) (F : Finset (Vertex N)) (μ : Measure (Mask N)) : Prop where
  prob : IsProbabilityMeasure μ
  sparse : ∀ S : Finset (Edge N), (∀ e ∈ S, e.1 ∉ F) → μ.real {m | ∀ e ∈ S, m e = true} ≤ p ^ S.card

/-- The smallest mean value of `f` in these laws. -/
def worstMean (p : ℝ) (F : Finset (Vertex N)) (f : Mask N → ℝ) : ℝ :=
  sInf {x | ∃ μ : Measure (Mask N), IsFlagLaw p F μ ∧ x = ∫ m, f m ∂μ}

namespace FlagMix

/-! ### The laws at given flags -/

/-- The mask without erased edges. -/
lemma isFlagLaw_dirac {p : ℝ} (hp : 0 ≤ p) (F : Finset (Vertex N)) :
    IsFlagLaw p F (Measure.dirac (fun _ => false : Mask N)) where
  prob := inferInstance
  sparse S _ := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · simp
    · have h : {m : Mask N | ∀ e ∈ S, m e = true} ⊆ {m : Mask N | m e = true} := fun m hm => hm e he
      have hs : MeasurableSet {m : Mask N | m e = true} :=
        (measurable_pi_apply e : Measurable fun m : Mask N => m e) (measurableSet_singleton true)
      have h0 : (Measure.dirac (fun _ => false : Mask N)) {m : Mask N | m e = true} = 0 := by
        rw [Measure.dirac_apply' _ hs]; simp
      rw [measureReal_def, measure_mono_null h h0]
      simpa using pow_nonneg hp _

lemma nonempty_means {p : ℝ} (hp : 0 ≤ p) (F : Finset (Vertex N)) (f : Mask N → ℝ) :
    {x | ∃ μ : Measure (Mask N), IsFlagLaw p F μ ∧ x = ∫ m, f m ∂μ}.Nonempty :=
  ⟨_, _, isFlagLaw_dirac hp F, rfl⟩

/-- A law that almost attains the smallest mean. -/
lemma exists_law {p : ℝ} (hp : 0 ≤ p) (F : Finset (Vertex N)) (f : Mask N → ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∃ μ : Measure (Mask N), IsFlagLaw p F μ ∧ ∫ m, f m ∂μ ≤ worstMean p F f + η := by
  obtain ⟨x, ⟨μ, hμ, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (nonempty_means hp F f)
    (lt_add_of_pos_right (worstMean p F f) hη)
  exact ⟨μ, hμ, hx.le⟩

/-- The edges of `S` that start outside of `F` control the erasure of `S`. -/
lemma erased_le {p : ℝ} {F : Finset (Vertex N)} {μ : Measure (Mask N)} (hμ : IsFlagLaw p F μ)
    (S : Finset (Edge N)) :
    μ.real {m | ∀ e ∈ S, m e = true} ≤ p ^ (S.filter fun e => e.1 ∉ F).card := by
  have := hμ.prob
  have h : {m : Mask N | ∀ e ∈ S, m e = true} ⊆
      {m : Mask N | ∀ e ∈ (S.filter fun e => e.1 ∉ F), m e = true} :=
    fun m hm e he => hm e (Finset.mem_filter.1 he).1
  have h' := hμ.sparse (S.filter fun e => e.1 ∉ F) fun e he => (Finset.mem_filter.1 he).2
  exact (measureReal_mono h (measure_ne_top μ _)).trans h'

/-! ### Counting -/

/-- At most two edges start at a vertex. -/
lemma card_le_two_mul (T : Finset (Edge N)) : T.card ≤ 2 * (T.image Prod.fst).card := by
  have h : T ⊆ (T.image Prod.fst) ×ˢ (Finset.univ : Finset Dir) := fun e he =>
    Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ he, Finset.mem_univ _⟩
  have h2 : (Finset.univ : Finset Dir).card = 2 := rfl
  have := Finset.card_le_card h
  rw [Finset.card_product, h2] at this
  omega

/-- The part of `S` with flags is one of the subsets of `S`. -/
lemma pow_le_sum {p : ℝ} (hp : 0 ≤ p) (F : Finset (Vertex N)) (S : Finset (Edge N)) :
    p ^ (S.filter fun e => e.1 ∉ F).card ≤
      ∑ T ∈ S.powerset, if T.image Prod.fst ⊆ F then p ^ (S.card - T.card) else 0 := by
  have hT : (S.filter fun e => e.1 ∈ F) ∈ S.powerset :=
    Finset.mem_powerset.2 (Finset.filter_subset _ _)
  have h := Finset.single_le_sum (s := S.powerset)
    (f := fun T => if T.image Prod.fst ⊆ F then p ^ (S.card - T.card) else 0)
    (fun T _ => by split_ifs <;> positivity) hT
  refine le_trans (le_of_eq ?_) h
  have hs : (S.filter fun e => e.1 ∈ F).image Prod.fst ⊆ F := fun x hx => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
    exact (Finset.mem_filter.1 he).2
  have hc := Finset.card_filter_add_card_filter_not (s := S) (fun e : Edge N => e.1 ∈ F)
  simp only [ite_eq_left hs]
  congr 1
  omega

/-- The weighted sum over the flags. -/
lemma sum_pow_le [NeZero N] {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {v : Finset (Vertex N) → ℝ}
    (hv : ∀ F, 0 ≤ v F)
    (h : ∀ V : Finset (Vertex N), ∑ F with V ⊆ F, v F ≤ (p ^ 2) ^ V.card * ∑ F, v F)
    (S : Finset (Edge N)) :
    ∑ F, v F * p ^ (S.filter fun e => e.1 ∉ F).card ≤ (2 * p) ^ S.card * ∑ F, v F := by
  have hW : 0 ≤ ∑ F, v F := Finset.sum_nonneg fun F _ => hv F
  calc ∑ F, v F * p ^ (S.filter fun e => e.1 ∉ F).card
      ≤ ∑ F, v F * ∑ T ∈ S.powerset,
          if T.image Prod.fst ⊆ F then p ^ (S.card - T.card) else 0 :=
        Finset.sum_le_sum fun F _ => mul_le_mul_of_nonneg_left (pow_le_sum hp F S) (hv F)
    _ = ∑ T ∈ S.powerset, p ^ (S.card - T.card) * ∑ F with T.image Prod.fst ⊆ F, v F := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun F _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ T ∈ S.powerset, p ^ S.card * ∑ F, v F := by
        refine Finset.sum_le_sum fun T hT => ?_
        have hc := Finset.card_le_card (Finset.mem_powerset.1 hT)
        have hq : (p ^ 2) ^ (T.image Prod.fst).card ≤ p ^ T.card := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one hp hp1 (card_le_two_mul T)
        calc p ^ (S.card - T.card) * ∑ F with T.image Prod.fst ⊆ F, v F
            ≤ p ^ (S.card - T.card) * (p ^ T.card * ∑ F, v F) :=
              mul_le_mul_of_nonneg_left ((h _).trans (mul_le_mul_of_nonneg_right hq hW))
                (pow_nonneg hp _)
          _ = p ^ S.card * ∑ F, v F := by
              rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hc]
    _ = (2 * p) ^ S.card * ∑ F, v F := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_pow]
        push_cast; ring

/-! ### The mixture of the laws -/

/-- The mixture of laws with weights `u`. -/
def mixture [NeZero N] (u : Finset (Vertex N) → ℝ) (μ : Finset (Vertex N) → Measure (Mask N)) :
    Measure (Mask N) := ∑ F, ENNReal.ofReal (u F) • μ F

lemma isProbabilityMeasure_mixture [NeZero N] {u : Finset (Vertex N) → ℝ}
    {μ : Finset (Vertex N) → Measure (Mask N)} (hu : ∀ F, 0 ≤ u F) (hu1 : ∑ F, u F = 1)
    (hμ : ∀ F, IsProbabilityMeasure (μ F)) : IsProbabilityMeasure (mixture u μ) := by
  refine ⟨?_⟩
  simp only [mixture, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun F _ => hu F, hu1, ENNReal.ofReal_one]

lemma mixture_real [NeZero N] {u : Finset (Vertex N) → ℝ}
    {μ : Finset (Vertex N) → Measure (Mask N)} (hu : ∀ F, 0 ≤ u F)
    (hμ : ∀ F, IsProbabilityMeasure (μ F)) (A : Set (Mask N)) :
    (mixture u μ).real A = ∑ F, u F * (μ F).real A := by
  simp only [measureReal_def, mixture, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum fun F _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hu F)]

lemma integral_mixture [NeZero N] {u : Finset (Vertex N) → ℝ}
    {μ : Finset (Vertex N) → Measure (Mask N)} (hu : ∀ F, 0 ≤ u F)
    (hμ : ∀ F, IsProbabilityMeasure (μ F)) (f : Mask N → ℝ) :
    ∫ m, f m ∂(mixture u μ) = ∑ F, u F * ∫ m, f m ∂(μ F) := by
  rw [mixture, integral_finsetSum_measure fun F _ =>
    (Integrable.of_finite (μ := μ F)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hu F), smul_eq_mul]

/-- A bound for all sparse laws holds for the smallest means on the average over the flags. -/
lemma le_sum_worstMean [NeZero N] {p p₀ c : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hp₀ : 2 * p ≤ p₀)
    (f : Mask N → ℝ)
    (hf : ∀ (μ : Measure (Mask N)) [IsProbabilityMeasure μ], Planar.ErasureBound p₀ μ →
      c ≤ ∫ m, f m ∂μ)
    {v : Finset (Vertex N) → ℝ} (hv : ∀ F, 0 ≤ v F)
    (h : ∀ V : Finset (Vertex N), ∑ F with V ⊆ F, v F ≤ (p ^ 2) ^ V.card * ∑ F, v F) :
    c * ∑ F, v F ≤ ∑ F, v F * worstMean p F f := by
  rcases (Finset.sum_nonneg fun F _ => hv F : 0 ≤ ∑ F, v F).eq_or_lt with hW | hW
  · have h0 : ∀ F, v F = 0 := fun F =>
      (Finset.sum_eq_zero_iff_of_nonneg fun F _ => hv F).1 hW.symm F (Finset.mem_univ F)
    simp [h0]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hη : 0 < δ / ∑ F, v F := div_pos hδ hW
  choose μ hμ hμf using fun F => exists_law hp F f hη
  have hu : ∀ F, 0 ≤ v F / ∑ F, v F := fun F => div_nonneg (hv F) hW.le
  have hu1 : ∑ F, v F / ∑ F, v F = 1 := by rw [← Finset.sum_div, div_self hW.ne']
  have hP : ∀ F, IsProbabilityMeasure (μ F) := fun F => (hμ F).prob
  have := isProbabilityMeasure_mixture hu hu1 hP
  have hE : Planar.ErasureBound p₀ (mixture (fun F => v F / ∑ F, v F) μ) := fun S => by
    rw [mixture_real hu hP]
    calc ∑ F, v F / (∑ F, v F) * (μ F).real {m | ∀ e ∈ S, m e = true}
        ≤ ∑ F, v F / (∑ F, v F) * p ^ (S.filter fun e => e.1 ∉ F).card :=
          Finset.sum_le_sum fun F _ => mul_le_mul_of_nonneg_left (erased_le (hμ F) S) (hu F)
      _ = (∑ F, v F * p ^ (S.filter fun e => e.1 ∉ F).card) / ∑ F, v F := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun F _ => by ring
      _ ≤ (2 * p) ^ S.card := (div_le_iff₀ hW).2 (sum_pow_le hp hp1 hv h S)
      _ ≤ p₀ ^ S.card := pow_le_pow_left₀ (by positivity) hp₀ _
  have key := hf _ hE
  rw [integral_mixture hu hP] at key
  have h₁ : ∑ F, v F / (∑ F, v F) * ∫ m, f m ∂(μ F) =
      (∑ F, v F * ∫ m, f m ∂(μ F)) / ∑ F, v F := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun F _ => by ring
  rw [h₁, le_div_iff₀ hW] at key
  calc c * ∑ F, v F ≤ ∑ F, v F * ∫ m, f m ∂(μ F) := key
    _ ≤ ∑ F, v F * (worstMean p F f + δ / ∑ F, v F) :=
        Finset.sum_le_sum fun F _ => mul_le_mul_of_nonneg_left (hμf F) (hv F)
    _ = ∑ F, v F * worstMean p F f + δ := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [← Finset.sum_mul, mul_div_cancel₀ _ hW.ne']

/-! ### Extended weights -/

/-- From real weights to weights in `ℝ≥0∞`. -/
lemma ofReal_mul_sum_le {ι : Type*} [Fintype ι] {w : ι → ℝ≥0∞} (hw : ∑ i, w i ≠ ⊤) {c : ℝ}
    (hc : 0 ≤ c) {g : ι → ℝ} (h : c * ∑ i, (w i).toReal ≤ ∑ i, (w i).toReal * g i) :
    ENNReal.ofReal c * ∑ i, w i ≤ ∑ i, w i * ENNReal.ofReal (g i) := by
  have hi : ∀ i, w i ≠ ⊤ := fun i => ENNReal.sum_ne_top.1 hw i (Finset.mem_univ i)
  have h₁ : ENNReal.ofReal c * ∑ i, w i = ENNReal.ofReal (c * ∑ i, (w i).toReal) := by
    rw [ENNReal.ofReal_mul hc, ← ENNReal.toReal_sum fun i _ => hi i, ENNReal.ofReal_toReal hw]
  rw [h₁]
  refine (ENNReal.ofReal_le_ofReal h).trans ((Finset.le_sum_of_subadditive ENNReal.ofReal
    ENNReal.ofReal_zero.le (fun _ _ => ENNReal.ofReal_add_le) _ _).trans (le_of_eq ?_))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hi i)]

/-- The rarity of the flags for the real weights. -/
lemma toReal_rare [NeZero N] {q : ℝ} (hq : 0 ≤ q) {w : Finset (Vertex N) → ℝ≥0∞}
    (hw : ∑ F, w F ≠ ⊤) (V : Finset (Vertex N))
    (h : ∑ F with V ⊆ F, w F ≤ ENNReal.ofReal (q ^ V.card) * ∑ F, w F) :
    ∑ F with V ⊆ F, (w F).toReal ≤ q ^ V.card * ∑ F, (w F).toReal := by
  have hi : ∀ F, w F ≠ ⊤ := fun F => ENNReal.sum_ne_top.1 hw F (Finset.mem_univ F)
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hq _),
    ENNReal.toReal_sum fun F _ => hi F, ENNReal.toReal_sum fun F _ => hi F] at this

end FlagMix

end BoseGas2D.Gas
