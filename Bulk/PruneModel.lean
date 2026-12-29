module

public import Bulk.ChoiceMarginal

/-! # Marginals of a gas of marked points with pair exclusions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Prune

open MeasureTheory Set
open scoped ENNReal

variable {ι : Type} [DecidableEq ι]

/-- The activities need not be normalized. In particular some rows may have zero integral. -/
structure Model (ι : Type) where
  μ : ι → Measure Space
  bound : ∀ i, μ i univ ≤ 1
  safe : ι → Space → ι → Set Space
  symm : ∀ i x j y, y ∈ safe i x j ↔ x ∈ safe j y i
  meas : ∀ i j, MeasurableSet {p : Space × Space | p.2 ∈ safe i p.1 j}

variable (M : Model ι) {U : Finset ι} {A : ι → Set Space} {i : ι}

instance (i : ι) : IsFiniteMeasure (M.μ i) := ⟨(M.bound i).trans_lt ENNReal.one_lt_top⟩

def Model.event (U : Finset ι) (A : ι → Set Space) : Set (ι → Space) :=
  {y | (∀ i ∈ U, y i ∈ A i) ∧ (∀ i ∈ U, ∀ j ∈ U, i ≠ j → y j ∈ M.safe i (y i) j)}

def Model.restrict (A : ι → Set Space) (i : ι) (x : Space) : ι → Set Space :=
  fun j => A j ∩ M.safe i x j

lemma Model.meas_safe (i : ι) (x : Space) (j : ι) : MeasurableSet (M.safe i x j) :=
  (M.meas i j).preimage (measurable_const (a := x) |>.prodMk measurable_id)

lemma Model.meas_restrict (h : ∀ j, MeasurableSet (A j)) (i : ι) (x : Space) :
    ∀ j, MeasurableSet (M.restrict A i x j) := fun j => (h j).inter (M.meas_safe i x j)

lemma Model.meas_event (U : Finset ι) (h : ∀ j, MeasurableSet (A j)) :
    MeasurableSet (M.event U A) := by
  unfold event
  simp only [setOf_and, setOf_forall]
  refine MeasurableSet.inter
    (.biInter (Finset.countable_toSet U) fun i _ => (h i).preimage (measurable_pi_apply i))
    (.biInter (Finset.countable_toSet U) fun i _ =>
      .biInter (Finset.countable_toSet U) fun j _ => .iInter fun _ => ?_)
  have hm : Measurable (fun y : ι → Space => (y i,y j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  exact (M.meas i j).preimage hm

def Model.raw (U : Finset ι) (A : ι → Set Space) : ℝ≥0∞ :=
  lmarginal M.μ U ((M.event U A).indicator 1) 0

def Model.Z (A : ι → Set Space) (U : Finset ι) : ℝ := (M.raw U A).toReal

lemma Model.raw_le (U : Finset ι) (A : ι → Set Space) : M.raw U A ≤ 1 := by
  refine le_trans (b := ∫⁻ _ : U → Space, (1 : ℝ≥0∞) ∂Measure.pi fun j : U => M.μ j)
    (lintegral_mono fun _ => ?_) ?_
  · exact indicator_le_self' (fun _ _ => zero_le) _
  rw [lintegral_const,one_mul,Measure.pi_univ]
  exact Finset.prod_le_one' fun i _ => M.bound i

lemma Model.finite (U : Finset ι) (A : ι → Set Space) : M.raw U A ≠ ⊤ :=
  ((M.raw_le U A).trans_lt ENNReal.one_lt_top).ne

lemma Model.nn (U : Finset ι) (A : ι → Set Space) : 0 ≤ M.Z A U := ENNReal.toReal_nonneg

lemma Model.le (U : Finset ι) (A : ι → Set Space) : M.Z A U ≤ 1 := by
  simpa [Z] using ENNReal.toReal_mono ENNReal.one_ne_top (M.raw_le U A)

@[simp] lemma Model.raw_empty (A : ι → Set Space) : M.raw ∅ A = 1 := by
  simp [raw, lmarginal_empty,event]

@[simp] lemma Model.Z_empty (A : ι → Set Space) : M.Z A ∅ = 1 := by simp [Z]

lemma Model.split (hi : i ∉ U) (x : Space) :
    lmarginal M.μ U ((M.event (insert i U) A).indicator 1) (Function.update 0 i x) =
      (A i).indicator (fun t => M.raw U (M.restrict A i t)) x := by
  classical
  have h (y : U → Space) :
      Function.updateFinset (Function.update (0 : ι → Space) i x) U y ∈ M.event (insert i U) A ↔
        x ∈ A i ∧ Function.updateFinset (0 : ι → Space) U y ∈ M.event U (M.restrict A i x) := by
    have he (j : ι) (hj : j ∈ U) :
        Function.updateFinset (Function.update (0 : ι → Space) i x) U y j =
          Function.updateFinset (0 : ι → Space) U y j := by simp [Function.updateFinset_def,hj]
    simp only [event,mem_ofPred_eq,Finset.forall_mem_insert,
      Choice.updateFinset_of_notMem _ _ hi, Function.update_self, restrict,mem_inter_iff]
    constructor
    · rintro ⟨⟨hx,hA⟩,⟨-,hB⟩,hC⟩
      refine ⟨hx, fun j hj => ⟨?_,?_⟩,fun j hj k hk hne => ?_⟩
      · rw [← he j hj];exact hA j hj
      · rw [← he j hj];exact hB j hj (by grind)
      · rw [← he j hj,← he k hk];exact (hC j hj).2 k hk hne
    · rintro ⟨hx,hA,hB⟩
      refine ⟨⟨hx,fun j hj => ?_⟩,⟨fun h => (h rfl).elim,fun j hj _ => ?_⟩,
        fun j hj => ⟨fun _ => ?_, fun k hk hne => ?_⟩⟩
      · rw [he j hj]; exact (hA j hj).1
      · rw [he j hj]; exact (hA j hj).2
      · rw [he j hj,M.symm];exact (hA j hj).2
      · rw [he j hj,he k hk];exact hB j hj k hk hne
  by_cases hx : x ∈ A i
  · rw [indicator_of_mem hx]
    refine lintegral_congr fun y => ?_
    simp only [indicator, h y,hx,true_and,Pi.one_apply]
  · rw [indicator_of_notMem hx,← lintegral_zero (μ := Measure.pi fun j : U => M.μ j)]
    refine lintegral_congr fun y => indicator_of_notMem (fun h' => hx ((h y).mp h').1) _

end Bulk.Prune
