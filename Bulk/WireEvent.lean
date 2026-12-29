module

public import Bulk.WireAverage

/-! # Elementary event bounds for finite laws -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire



open Classical

def mark (p : Prop) : ℝ := if p then 1 else 0

@[simp] lemma mark_true {p : Prop} (h : p) : mark p = 1 := ite_eq_left h
@[simp] lemma mark_false {p : Prop} (h : ¬ p) : mark p = 0 := ite_eq_right h

lemma mark_nn (p : Prop) : 0 ≤ mark p := by unfold mark; split <;> norm_num
lemma mark_le (p : Prop) : mark p ≤ 1 := by unfold mark; split <;> norm_num

lemma mark_imp {p q : Prop} (h : p → q) : mark p ≤ mark q := by
  by_cases hp : p
  · rw [mark_true hp,mark_true (h hp)]
  · rw [mark_false hp]
    exact mark_nn _

lemma mark_and (p q : Prop) : mark (p ∧ q) = mark p * mark q := by
  by_cases hp : p <;> by_cases hq : q <;> norm_num [mark,hp,hq]

lemma mark_not (p : Prop) : mark (¬ p) = 1 - mark p := by
  by_cases hp : p <;> norm_num [mark,hp]

lemma mark_or (p q : Prop) : mark (p ∨ q) ≤ mark p + mark q := by
  by_cases hp : p <;> by_cases hq : q <;> norm_num [mark,hp,hq]

lemma mark_union {α : Type*} (s : Finset α) {p : Prop} {q : α → Prop}
    (h : p → ∃ a ∈ s, q a) : mark p ≤ ∑ a ∈ s, mark (q a) := by
  by_cases hp : p
  · obtain ⟨a,ha,he⟩ := h hp
    exact (mark_imp (fun _ => he)).trans
      (Finset.single_le_sum (f := fun a => mark (q a)) (fun _ _ => mark_nn _) ha)
  · rw [mark_false hp]
    exact Finset.sum_nonneg fun _ _ => mark_nn _

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {p q : Ω → Prop}

def chance (w : Ω → ℝ) (p : Ω → Prop) := avg w (fun ω => mark (p ω))

lemma UnitLaw.chance_nn (hw : UnitLaw w) (p : Ω → Prop) : 0 ≤ chance w p :=
  hw.nonneg fun _ => mark_nn _

lemma UnitLaw.chance_le (hw : UnitLaw w) (p : Ω → Prop) : chance w p ≤ 1 :=
  (hw.mono (g := fun _ => (1:ℝ)) fun _ => mark_le _).trans (hw.const _).le

lemma UnitLaw.chance_mono (hw : UnitLaw w) (h : ∀ i, p i → q i) : chance w p ≤ chance w q :=
  hw.mono fun i => mark_imp (h i)

lemma UnitLaw.union_est (hw : UnitLaw w) {α : Type*} {s : Finset α} (Q : α → Ω → Prop)
    (h : ∀ i, p i → ∃ a ∈ s, Q a i) : chance w p ≤ ∑ a ∈ s, chance w (Q a) := by
  refine le_trans (hw.mono (fun i => mark_union s (q := fun a => Q a i) (h i))) ?_
  exact (avg_sum w s (fun a i => mark (Q a i))).le

lemma UnitLaw.either (hw : UnitLaw w) {r : Ω → Prop} (h : ∀ i, p i → q i ∨ r i) :
    chance w p ≤ chance w q + chance w r := by
  refine (hw.mono fun i => (mark_imp (h i)).trans (mark_or _ _)).trans ?_
  exact (avg_add _ _ _).le

lemma impossible (w : Ω → ℝ) (h : ∀ i, ¬p i) : chance w p = 0 := by
  simp only [chance,mark_false (h _),avg_zero]

lemma UnitLaw.bound {r : ℝ} (hw : UnitLaw w) {f : Ω → ℝ} (h : ∀ i, f i ≤ r) : avg w f ≤ r :=
  (hw.mono h).trans (hw.const r).le

end Bulk.Wire
