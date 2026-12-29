module

public import Bulk.PruneLoss

/-! # A positive deletion expansion with lower and upper insertion bounds -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Prune

open MeasureTheory Set
open scoped ENNReal

variable {ι : Type} [DecidableEq ι]

variable {M : Model ι} {c : ℝ} {δ : ι → ι → ℝ} {q : ι → ℝ}
  {U S : Finset ι} {A B : ι → Set Space} {i : ι}

lemma Valid.half (h : Valid M c δ q A U) (ih : Before M c δ q U)
    (hi : i ∈ U) {x : Space} (hx : x ∈ A i) (hq : ∀ j ∈ U.erase i, q j ≠ 0) :
    M.R q A (U.erase i) / 2 ≤ M.R q (M.restrict A i x) (U.erase i) := by
  have hp := h.previous ih hi
  have hl := (hp.loss _ (h.freeze hi hx) (fun _ _ => inter_subset_left)).2
  let Z := M.R q A (U.erase i)
  have hc := h.pos
  apply le_of_mul_le_mul_left _ hc
  have hb := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i U)
    (fun j _ _ => h.dn i j)).trans (h.budget i hi)
  have he : c * (Z - M.R q (M.restrict A i x) (U.erase i)) ≤ c / 2 * Z := by
    refine (mul_le_mul_of_nonneg_left hl hc.le).trans ?_
    rw [Finset.mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hp.nn)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [mul_left_comm]
    have hh : (M.μ j).real (A j \ M.restrict A i x j) ≤ δ i j := by
      refine le_trans (measureReal_mono ?_) (h.cost i hi x hx j (Finset.mem_of_mem_erase hj))
      exact fun _ ha => ⟨ha.1, fun ht => ha.2 ⟨ha.1,ht⟩⟩
    exact (mul_le_mul_of_nonneg_left (hp.lower j hj (hq j hj)) measureReal_nonneg).trans
      (mul_le_mul_of_nonneg_right hh hp.nn)
  dsimp only [Z] at he
  linarith

lemma Valid.upper (h : Valid M c δ q A U) (ih : Before M c δ q U)
    (hi : i ∈ U) : M.R q A U ≤ M.R q A (U.erase i) := by
  have nn := (h.previous ih hi).nn
  rw [h.rec_site hi]
  refine (sub_le_self _ (mul_nonneg (h.qn i) nn)).trans ?_
  have hu : (M.μ i).real univ ≤ 1 := by
    simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top (M.bound i)
  have hh := mul_le_mul_of_nonneg_right hu nn
  rw [one_mul,← smul_eq_mul, ← integral_const] at hh
  refine le_trans (integral_mono (M.core_int q h.sets (Finset.notMem_erase i U))
    (integrable_const _) (fun x => ?_)) hh
  by_cases hx : x ∈ A i
  · rw [Model.core,indicator_of_mem hx];exact (h.point ih hi hx).2
  · simpa [Model.core,hx] using nn

lemma Valid.full (h : Valid M c δ q A U) (ih : Before M c δ q U) (hi : i ∈ U)
    (hq : ∀ j ∈ U, q j ≠ 0) :
    c * M.R q A (U.erase i) ≤ M.R q A U := by
  have nn := (h.previous ih hi).nn
  have hr : 4*c ≤ (M.μ i).real (A i) :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => h.dn j i))
      (h.reserve i hi (hq i hi))
  let Z := M.R q A (U.erase i)
  have hb : (M.μ i).real (A i) * (Z / 2) ≤ ∫ x, M.core q A i (U.erase i) x ∂M.μ i := by
    rw [← smul_eq_mul,← integral_indicator_const _ (h.sets i)]
    refine integral_mono ((integrable_const _).indicator (h.sets i))
      (M.core_int q h.sets (Finset.notMem_erase i U)) (fun x => ?_)
    by_cases hx : x ∈ A i
    · rw [Model.core,indicator_of_mem hx,indicator_of_mem hx]
      exact h.half ih hi hx (fun j hj => hq j (Finset.mem_of_mem_erase hj))
    · simp [Model.core,hx]
  rw [h.rec_site hi]
  dsimp only [Z] at hb
  linarith [mul_le_mul_of_nonneg_right hr nn,mul_le_mul_of_nonneg_right (h.qc i) nn]

lemma Valid.zero_row (h : Valid M c δ q A U) (hi : i ∈ U) (hi0 : q i = 0) :
    M.R q A U = ∫ x, M.core q A i (U.erase i) x ∂M.μ i := by
  rw [h.rec_site hi,hi0,zero_mul,sub_zero]

lemma Valid.lower (h : Valid M c δ q A U) (ih : Before M c δ q U) (hi : i ∈ U)
    (hq : q i ≠ 0) : c * M.R q A (U.erase i) ≤ M.R q A U := by
  by_cases hall : ∀ j ∈ U, q j ≠ 0
  · exact h.full ih hi hall
  push Not at hall
  obtain ⟨j,hj,hj0⟩ := hall
  have hne : j ≠ i := fun hj' => hq (hj' ▸ hj0)
  rw [h.zero_row hj hj0,
      (h.sub (Finset.erase_subset i U)).zero_row (Finset.mem_erase.mpr ⟨hne,hj⟩) hj0,
      ← integral_const_mul]
  refine integral_mono ((M.core_int q h.sets (Finset.notMem_erase j (U.erase i))).const_mul c)
    (M.core_int q h.sets (Finset.notMem_erase j U)) (fun x => ?_)
  by_cases hx : x ∈ A j
  · simp only [Model.core,indicator_of_mem hx]
    rw [Finset.erase_right_comm]
    exact (ih _ (Finset.erase_ssubset hj) _ (h.freeze hj hx)).lower i
      (Finset.mem_erase.mpr ⟨hne.symm,hi⟩) hq
  · simp [Model.core,hx]

lemma Valid.stable (h : Valid M c δ q A U) : Stable M c δ q A U := by
  induction U using Finset.strongInductionOn generalizing A with
  | _ U ih =>
    refine ⟨?_, fun _ hi => h.lower ih hi,fun _ hi => h.upper ih hi,fun _ => h.loss ih⟩
    rcases U.eq_empty_or_nonempty with hU | ⟨i,hi⟩
    · simp [hU,Model.R]
    by_cases hz : q i = 0
    · rw [h.zero_row hi hz]
      exact integral_nonneg fun x => indicator_nonneg (fun t ht => (h.point ih hi ht).1) x
    · exact le_trans (mul_nonneg h.pos.le (h.previous ih hi).nn) (h.lower ih hi hz)

end Bulk.Prune
