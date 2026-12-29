module

public import Bulk.PruneIntegral

/-! # A reserve of mass stable under freezing one point -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Prune

open MeasureTheory Set
open scoped ENNReal

variable {ι : Type} [DecidableEq ι]

/-- A row only needs a lower bound when it is assigned a nonzero deletion parameter.
Each future obstacle gets its own budget. -/
structure Valid (M : Model ι) (c : ℝ) (δ : ι → ι → ℝ) (q : ι → ℝ)
    (A : ι → Set Space) (U : Finset ι) : Prop where
  pos : 0 < c
  dn : ∀ i j, 0 ≤ δ i j
  budget : ∀ i ∈ U, ∑ j ∈ U, δ i j ≤ c / 2
  qn : ∀ i, 0 ≤ q i
  qc : ∀ i, q i ≤ c
  sets : ∀ i, MeasurableSet (A i)
  cost : ∀ i ∈ U, ∀ x ∈ A i, ∀ j ∈ U,
    (M.μ j).real (A j \ M.safe i x j) ≤ δ i j
  reserve : ∀ j ∈ U, q j ≠ 0 → 4*c + ∑ i ∈ U, δ i j ≤ (M.μ j).real (A j)

variable {M : Model ι} {c : ℝ} {δ : ι → ι → ℝ} {q : ι → ℝ}
  {U S : Finset ι} {A B : ι → Set Space} {i : ι}

lemma Valid.sub (h : Valid M c δ q A U) (hS : S ⊆ U) :
    Valid M c δ q A S where
  pos := h.pos
  dn := h.dn
  budget i hi := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hS
    (fun j _ _ => h.dn i j)) (h.budget i (hS hi))
  qn := h.qn
  qc := h.qc
  sets := h.sets
  cost i hi x hx j hj := h.cost i (hS hi) x hx j (hS hj)
  reserve j hj hq := le_trans (add_le_add_right
    (Finset.sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => h.dn i j)) _) (h.reserve j (hS hj) hq)

lemma Valid.freeze (h : Valid M c δ q A U) (hi : i ∈ U) {x : Space} (hx : x ∈ A i) :
    Valid M c δ q (M.restrict A i x) (U.erase i) where
  pos := h.pos
  dn := h.dn
  budget := (h.sub (Finset.erase_subset _ _)).budget
  qn := h.qn
  qc := h.qc
  sets := M.meas_restrict h.sets i x
  cost k hk y hy j hj := by
    refine le_trans (measureReal_mono ?_) (h.cost k (Finset.mem_of_mem_erase hk)
      y hy.1 j (Finset.mem_of_mem_erase hj))
    exact fun _ ha => ⟨ha.1.1,ha.2⟩
  reserve j hj hq := by
    have hr := h.reserve j (Finset.mem_of_mem_erase hj) hq
    have hc := h.cost i hi x hx j (Finset.mem_of_mem_erase hj)
    have he := measureReal_inter_add_sdiff (μ := M.μ j) (s := A j) (M.meas_safe i x j)
    rw [← Finset.sum_erase_add _ _ hi] at hr
    unfold Model.restrict
    linarith

lemma Valid.between (h : Valid M c δ q A U) (hb : Valid M c δ q B U)
    {C : ι → Set Space} (hm : ∀ i, MeasurableSet (C i)) (h1 : ∀ i ∈ U, B i ⊆ C i)
    (h2 : ∀ i ∈ U, C i ⊆ A i) : Valid M c δ q C U where
  pos := h.pos
  dn := h.dn
  budget := h.budget
  qn := h.qn
  qc := h.qc
  sets := hm
  cost i hi x hx j hj := le_trans (measureReal_mono (s₂ := A j \ M.safe i x j)
    (fun _ ht => ⟨h2 j hj ht.1,ht.2⟩)) (h.cost i hi x (h2 i hi hx) j hj)
  reserve j hj hq := (hb.reserve j hj hq).trans (measureReal_mono (h1 j hj))

lemma Valid.smaller (h : Valid M c δ q A U) {v : ι → ℝ} (h0 : ∀ i, 0 ≤ v i)
    (hv : ∀ i, v i ≤ q i) : Valid M c δ v A U :=
  { h with qn := h0, qc := fun i => (hv i).trans (h.qc i)
           reserve := fun j hj hj' => h.reserve j hj fun hz =>
             hj' (le_antisymm ((hv j).trans_eq hz) (h0 j)) }

/-- Three simultaneous induction bounds. -/
structure Stable (M : Model ι) (c : ℝ) (δ : ι → ι → ℝ) (q : ι → ℝ)
    (A : ι → Set Space) (U : Finset ι) : Prop where
  nn : 0 ≤ M.R q A U
  lower : ∀ i ∈ U, q i ≠ 0 → c * M.R q A (U.erase i) ≤ M.R q A U
  upper : ∀ i ∈ U, M.R q A U ≤ M.R q A (U.erase i)
  loss : ∀ B, Valid M c δ q B U → (∀ i ∈ U, B i ⊆ A i) →
    0 ≤ M.R q A U - M.R q B U ∧ M.R q A U - M.R q B U ≤
      ∑ i ∈ U, (M.μ i).real (A i \ B i) * M.R q A (U.erase i)

def Before (M : Model ι) (c : ℝ) (δ : ι → ι → ℝ) (q : ι → ℝ) (U : Finset ι) : Prop :=
  ∀ S, S ⊂ U → ∀ A, Valid M c δ q A S → Stable M c δ q A S

lemma Valid.previous (h : Valid M c δ q A U) (ih : Before M c δ q U)
    (hi : i ∈ U) : Stable M c δ q A (U.erase i) :=
  ih _ (Finset.erase_ssubset hi) _ (h.sub (Finset.erase_subset _ _))

lemma Valid.rec_site (h : Valid M c δ q A U) (hi : i ∈ U) :
    M.R q A U = (∫ x, M.core q A i (U.erase i) x ∂M.μ i) - q i * M.R q A (U.erase i) := by
  simpa only [Finset.insert_erase hi] using M.recursion q h.sets (Finset.notMem_erase i U)

end Bulk.Prune
