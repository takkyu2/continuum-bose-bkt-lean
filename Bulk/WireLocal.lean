module

public import Bulk.WireRead
public import Bulk.WireTangent

/-! # Path-local tests and an entropy functional -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire

variable {ι : Type*} [DecidableEq ι]

open Classical
open Real (log)

def success (P T : Finset ι) (π : Perm ι) : ℝ :=
  if ∀ j ∈ T, ink π P T j = 1 then 1 else 0

def LocalTest (P : Finset ι) (B : Perm ι → ι → ℝ) : Prop :=
  ∀ π, ∀ j ∈ P, 0 < B π j ∧ ∀ a b, Quiet π P j a b → B (swap a b * π) j = B π j

def score (P : Finset ι) (B : Perm ι → ι → ℝ) (π : Perm ι) := ∑ j ∈ P, log (B π j)

def charge (P : Finset ι) (B : Perm ι → ι → ℝ) (π : Perm ι) := (∑ j ∈ P, B π j) - (P.card:ℝ)

def gap (P T : Finset ι) (B : Perm ι → ι → ℝ) (m : ℝ) (π : Perm ι) :=
  success P T π * (score P B π + 4 * log m) - m * charge P B π

def slack (P T : Finset ι) (a b : ι) (π : Perm ι) :=
  (2 - ((touches π P a b).card : ℝ)) * success P T π

def stay (P : Finset ι) (B : Perm ι → ι → ℝ) (a b : ι) (π : Perm ι) :=
  (∑ j ∈ P, if Quiet π P j a b then B π j else 0) - (P.card:ℝ)

def adjust (P : Finset ι) (B : Perm ι → ι → ℝ) (a b : ι) (m s : ℝ) (π : Perm ι) (j : ι) :=
  if Quiet π P j a b then B π j else B π j * (m/s)

variable {P T : Finset ι} {B : Perm ι → ι → ℝ} {m s : ℝ}

omit [DecidableEq ι] in
lemma success_eq (P T : Finset ι) (π : Perm ι) :
    success P T π = 0 ∨ success P T π = 1 := by unfold success; split <;> simp

omit [DecidableEq ι] in
lemma success_nn (P T : Finset ι) (π : Perm ι) : 0 ≤ success P T π := by
  rcases success_eq P T π with h|h <;> simp [h]

omit [DecidableEq ι] in
lemma slack_bounds (P T : Finset ι) (a b : ι) (π : Perm ι) :
    0 ≤ slack P T a b π ∧ slack P T a b π ≤ 2 * success P T π := by
  have h : ((touches π P a b).card : ℝ) ≤ 2 := by exact_mod_cast touches_le π P a b
  exact ⟨mul_nonneg (sub_nonneg.mpr h) (success_nn _ _ _),
    mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) (success_nn _ _ _)⟩

variable [Fintype ι]

lemma slack_swap (ht : T ⊆ P) (a b : ι) (π : Perm ι) :
    slack P T a b (swap a b * π) = slack P T a b π := by
  rw [slack,slack,touches_swap]
  rcases (touches_le π P a b).eq_or_lt with e|e
  · simp [e]
  · have h : (∀ j ∈ T, ink (swap a b * π) P T j = 1) ↔ (∀ j ∈ T, ink π P T j = 1) :=
      forall_congr' fun i => forall_congr' fun hi => by rw [ink_all π P ht a b e i (ht hi)]
    unfold success
    split_ifs <;> grind

omit [Fintype ι] in
lemma LocalTest.stay_swap (hB : LocalTest P B) (a b : ι) (π : Perm ι) :
    stay P B a b (swap a b * π) = stay P B a b π := by
  unfold stay
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases h : Quiet π P j a b
  · simp [h,(hB π j hj).2 a b h]
  · simp [h]

omit [Fintype ι] in
lemma LocalTest.adjust (hB : LocalTest P B) (a b : ι) (hm : 0 < m) (hs : 0 < s) :
    LocalTest P (Wire.adjust P B a b m s) := by
  intro π j hj
  have h := hB π j hj
  constructor
  · unfold Wire.adjust
    split
    · exact h.1
    · exact mul_pos h.1 (div_pos hm hs)
  · intro c d hq
    have he : Quiet (swap c d * π) P j a b ↔ Quiet π P j a b := by
      simp only [Quiet,quiet_congr hq]
    simp only [Wire.adjust,he,h.2 c d hq]

omit [Fintype ι] in
lemma LocalTest.stay_le (hB : LocalTest P B) (a b : ι) (π : Perm ι) :
    stay P B a b π ≤ charge P B π := by
  refine sub_le_sub ?_ le_rfl
  refine Finset.sum_le_sum fun j hj => ?_
  split <;> simp [(hB π j hj).1.le]

end Bulk.Wire
