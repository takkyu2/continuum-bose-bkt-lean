module

public import Bulk.PruneModel
public import Bulk.PrunePolynomial

/-! # One-site recursion with a signed deletion term -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Prune

open MeasureTheory Set
open scoped ENNReal

variable {ι : Type} [DecidableEq ι]

variable (M : Model ι) {U : Finset ι} {A : ι → Set Space} {i : ι}

lemma Model.congr {M' : Model ι} {B : ι → Set Space} (he : ∀ j ∈ U, M.μ j = M'.μ j)
    (hs : M.safe = M'.safe) (h : ∀ j ∈ U, A j = B j) :
    M.Z A U = M'.Z B U := by
  have hf : M.event U A = M'.event U B := by
    ext y
    simp only [event,mem_ofPred_eq,hs]
    exact and_congr_left' (forall_congr' fun j => forall_congr' fun hj => by rw [h j hj])
  have hg : (fun j : U => M.μ j) = fun j : U => M'.μ j :=
    funext fun j => he _ j.property
  unfold Z raw lmarginal
  rw [hf,hg]

def Model.term (A : ι → Set Space) (i : ι) (S : Finset ι) (x : Space) : ℝ :=
  (A i).indicator (fun t => M.Z (M.restrict A i t) S) x

lemma Model.term_eq (hi : i ∉ U) (x : Space) :
    M.term A i U x =
    (lmarginal M.μ U ((M.event (insert i U) A).indicator 1) (Function.update 0 i x)).toReal := by
  rw [M.split hi]
  by_cases h : x ∈ A i <;> simp [term,h,Z]

lemma Model.term_meas (hA : ∀ j, MeasurableSet (A j)) (hi : i ∉ U) :
    Measurable (M.term A i U) := by
  simp_rw [funext (M.term_eq (A := A) hi)]
  have hm := (measurable_one.indicator (M.meas_event (insert i U) hA)).lmarginal (s := U) M.μ
  exact (hm.comp (show Measurable (fun x => Function.update (0 : ι → Space) i x) by fun_prop)).ennreal_toReal

lemma Model.term_int (hA : ∀ j, MeasurableSet (A j)) (hi : i ∉ U) :
    Integrable (M.term A i U) (M.μ i) := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (M.term_meas hA hi).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  by_cases h : x ∈ A i
  · rw [term,indicator_of_mem h,Real.norm_of_nonneg (M.nn _ _)]
    exact M.le _ _
  · simp [term,h]

lemma Model.step (hA : ∀ j, MeasurableSet (A j)) (hi : i ∉ U) :
    M.Z A (insert i U) = ∫ x, M.term A i U x ∂M.μ i := by
  have hn (x : Space) : 0 ≤ M.term A i U x :=
    indicator_nonneg (fun _ _ => M.nn _ _) _
  rw [Z,raw,lmarginal_insert _ (measurable_one.indicator (M.meas_event _ hA)) hi,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn)
      (M.term_int hA hi).aestronglyMeasurable]
  refine congrArg ENNReal.toReal (lintegral_congr fun x => ?_)
  rw [M.term_eq hi, ENNReal.ofReal_toReal]
  rw [M.split hi]
  by_cases h : x ∈ A i <;> simp [h,M.finite]

def Model.R (q : ι → ℝ) (A : ι → Set Space) (U : Finset ι) : ℝ :=
  poly q (M.Z A) U

def Model.core (q : ι → ℝ) (A : ι → Set Space) (i : ι) (U : Finset ι) (x : Space) : ℝ :=
  (A i).indicator (fun t => M.R q (M.restrict A i t) U) x

lemma Model.core_sum (q : ι → ℝ) (A : ι → Set Space) (i : ι) (U : Finset ι) :
    M.core q A i U = fun x => ∑ D ∈ U.powerset,
      (∏ j ∈ D, -q j) * M.term A i (U \ D) x := by
  funext x
  by_cases h : x ∈ A i <;> simp [core,R,term,h,poly]

lemma Model.core_int (q : ι → ℝ) (hA : ∀ j, MeasurableSet (A j)) (hi : i ∉ U) :
    Integrable (M.core q A i U) (M.μ i) := by
  rw [M.core_sum]
  exact integrable_finsetSum _ fun _ _ =>
    (M.term_int hA (fun h => hi (Finset.mem_sdiff.mp h).1)).const_mul _

lemma Model.recursion (q : ι → ℝ) (hA : ∀ j, MeasurableSet (A j)) (hi : i ∉ U) :
    M.R q A (insert i U) =
      (∫ x, M.core q A i U x ∂M.μ i) - q i * M.R q A U := by
  rw [R, poly_insert _ _ hi, M.core_sum,integral_finsetSum]
  · refine congrArg (· - q i * M.R q A U) (Finset.sum_congr rfl fun D _ => ?_)
    dsimp only
    rw [integral_const_mul, M.step (U := U \ D) hA (fun h => hi (Finset.mem_sdiff.mp h).1)]
  · exact fun _ _ => (M.term_int hA (fun h => hi (Finset.mem_sdiff.mp h).1)).const_mul _

lemma Model.R_congr (q : ι → ℝ) {B : ι → Set Space} (h : ∀ j ∈ U, A j = B j) :
    M.R q A U = M.R q B U :=
  poly_congr (fun _ _ => rfl)
    (fun _ hS => M.congr (fun _ _ => rfl) rfl (fun j hj => h j (hS hj)))

end Bulk.Prune
