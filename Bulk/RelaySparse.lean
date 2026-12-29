module

public import Bulk.RelayPool
public import Bulk.LayerMean

/-! # Simultaneous failures in disjoint planes under correlated erasures -/

@[expose] public section
noncomputable section

namespace Bulk.Relay
open Finset


open MeasureTheory BoseGas2D Cubic Layers
open scoped ENNReal

variable {n : ℕ} [NeZero n] {p q δ : ℝ} {μ : Measure (Mask n)} [IsProbabilityMeasure μ]

def Detect (q : ℝ) (l : Layer n) (P : Mask n → Prop) : Prop :=
  ∀ (ν : Measure (Mask n)) [IsProbabilityMeasure ν],
    Planar.ErasureBound q (ν.map fun m => restrict m l) →
    (∀ᵐ m ∂ν, ¬P m) → False

def erased (V : Finset (Edge n)) := {m : Mask n | ∀ e ∈ V, m e = true}

theorem force {l : Layer n} {P : Mask n → Prop} (h : Detect q l P) {A : Set (Mask n)}
    (he : 0 < μ.real A) (hb : ∀ m ∈ A, ¬ P m) :
    ∃ S : Finset (Planar.Edge n), S.Nonempty ∧
      μ.real A * q^S.card < μ.real (erased (S.image (edge l)) ∩ A) := by
  classical
  let ν := (μ A)⁻¹ • μ.restrict A
  have he₀ : μ A ≠ 0 := fun hz => by simp [measureReal_def,hz] at he
  haveI hν : IsProbabilityMeasure ν := ⟨by
    unfold ν
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel he₀ (measure_ne_top _ _)]⟩
  have hae : ∀ᵐ m ∂ν, ¬P m := by
    rw [ae_iff]
    have ha : ∀ᵐ m ∂μ.restrict A, ¬P m :=
      (ae_restrict_mem (MeasurableSet.of_discrete : MeasurableSet A)).mono hb
    rw [ae_iff] at ha
    simp only [ν,Measure.smul_apply,smul_eq_mul,ha,mul_zero]
  by_contra! hfail
  refine h ν ?_ hae
  intro S
  rcases S.eq_empty_or_nonempty with rfl | hs
  · haveI : IsProbabilityMeasure (ν.map fun m => restrict m l) :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance
    simp
  · rw [Measure.real,Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,restrict_erased]
    change ν.real (erased (S.image (edge l))) ≤ _
    have ht (B : Set (Mask n)) : ν.real B = (μ.real A)⁻¹ * μ.real (B ∩ A) := by
      rw [← measureReal_restrict_apply MeasurableSet.of_discrete]
      simp only [ν,measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv]
    rw [ht,inv_mul_le_iff₀ he]
    exact hfail S hs

variable {X : Type*}

/-- After charging prescribed erased edges to the joint probability,
there is still one factor δ available for every disjoint failed test. -/
theorem failures (hp : 0 < p) (hq : 0 < q) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hpq : p ≤ δ*q) (her : ErasureBound p μ)
    {l : X → Layer n} (hl : Function.Injective l)
    {P : X → Mask n → Prop} (hP : ∀ i, Detect q (l i) (P i))
    (s : Finset X) (V : Finset (Edge n))
    (hV : ∀ i ∈ s, ∀ e, edge (l i) e ∉ V) :
    μ.real (erased V ∩ {m | ∀ i ∈ s, ¬P i m}) ≤ p^V.card * δ^s.card := by
  classical
  induction s using Finset.induction_on generalizing V with
  | empty => simpa [erased] using her V
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi]
    let A := erased V ∩ {m | ∀ j ∈ insert i s, ¬ P j m}
    by_contra! hbad
    have hA : 0 < μ.real A := lt_trans (by positivity) hbad
    obtain ⟨S,hS,h⟩ := force (hP i) hA fun m hm => hm.2 i (mem_insert_self ..)
    let W := S.image (edge (l i))
    have hdw : Disjoint V W := by
      refine disjoint_left.mpr fun e he he' => ?_
      obtain ⟨e',_,rfl⟩ := mem_image.mp he'
      exact hV i (mem_insert_self ..) e' he
    have hV' (j : X) (hj : j ∈ s) (e : Planar.Edge n) : edge (l j) e ∉ V ∪ W := by
      intro he
      rcases mem_union.mp he with he | he
      · exact hV j (mem_insert_of_mem hj) _ he
      obtain ⟨e',_,h'⟩ := mem_image.mp he
      have h'' : (l i,e') = (l j,e) := (edges n).injective h'
      exact hi ((hl (congrArg Prod.fst h'')).symm ▸ hj)
    have hsub : erased W ∩ A ⊆ erased (V ∪ W) ∩ {m | ∀ j ∈ s, ¬P j m} := by
      rintro m ⟨hm,hv,hs⟩
      exact ⟨fun e he => (mem_union.mp he).elim (hv e) (hm e),
        fun j hj => hs j (mem_insert_of_mem hj)⟩
    have hc : (V ∪ W).card = V.card + S.card := by
      rw [card_union_of_disjoint hdw,card_image_of_injective _ (edge_injective _)]
    have ht := (measureReal_mono (μ := μ) hsub).trans (ih _ hV')
    rw [hc,pow_add] at ht
    have hpow : p^S.card ≤ δ * q^S.card := by
      refine (pow_le_pow_left₀ hp.le hpq _).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_of_le_one hd.le hd1 (card_pos.mpr hS)).trans_eq (pow_one δ)) (by positivity)
    refine (not_lt_of_ge ?_) h
    refine ht.trans (le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)) ?_)
    rw [pow_succ] at hbad
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hbad.le (by positivity))

theorem failure_product (hp : 0 < p) (hq : 0 < q) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hpq : p ≤ δ*q) (her : ErasureBound p μ)
    {l : X → Layer n} (hl : Function.Injective l)
    {P : X → Mask n → Prop} (hP : ∀ i, Detect q (l i) (P i))
    (s : Finset X) :
    (∫ m, ∏ i ∈ s, loss (P i m) ∂μ) ≤ δ^s.card := by
  classical
  let A := {m | ∀ i ∈ s, ¬P i m}
  have he : (fun m => ∏ i ∈ s, loss (P i m)) = A.indicator (fun _ => 1) := by
    funext m
    by_cases h : m ∈ A
    · rw [Set.indicator_of_mem h]
      exact prod_eq_one fun i hi => by simp [loss,h i hi]
    rw [Set.indicator_of_notMem h]
    change ¬ ∀ i ∈ s, ¬P i m at h
    push Not at h
    obtain ⟨i,hi,hp⟩ := h
    exact prod_eq_zero hi (by simp [loss,hp])
  rw [he,integral_indicator_const _ MeasurableSet.of_discrete,smul_eq_mul,mul_one]
  simpa [erased,A] using failures hp hq hd hd1 hpq her hl hP s ∅ (by simp)

end Bulk.Relay
