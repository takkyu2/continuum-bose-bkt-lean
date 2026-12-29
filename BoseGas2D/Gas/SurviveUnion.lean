-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for the high-density unit disk project on Lean 4.36.0.
module

public import Mathlib

/-!
# Two random subsets that meet many disjoint sets

The weights `U₁ S`, `U₂ S'` are such that prescribed points cost a factor `q` each. Then it costs a factor
`4 q` per set of a disjoint family for the union to cover at least half of each set.
-/

public section

open scoped ENNReal

namespace BoseGas2D.Gas.Survive

variable {ι κ : Type*} [DecidableEq ι]

/-- Weight a failure by the number of distinct witnesses. -/
theorem meet_le_sum {S₁ S₂ C : Finset ι} {p r : Prop} [Decidable p] [Decidable r]
    {D₁ D₂ : Finset ι} (a : ℝ≥0∞)
    (hp : p → (D₁ ⊆ S₁ ∧ D₂ ⊆ S₂ ∧ r) ∧ C.card ≤ 2 * (C ∩ (S₁ ∪ S₂)).card) :
    (C.card : ℝ≥0∞) * (if p then a else 0) ≤
      2 * ∑ i ∈ C, ((if insert i D₁ ⊆ S₁ ∧ D₂ ⊆ S₂ ∧ r then a else 0) +
        if D₁ ⊆ S₁ ∧ insert i D₂ ⊆ S₂ ∧ r then a else 0) := by
  split_ifs with h
  · obtain ⟨⟨h1, h2, h3⟩, hc⟩ := hp h
    have hcast : (C.card : ℝ≥0∞) ≤ 2 * ((C ∩ (S₁ ∪ S₂)).card : ℝ≥0∞) := by exact_mod_cast hc
    refine le_trans (mul_le_mul_left hcast _) ?_
    rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    apply mul_le_mul_right _ 2
    have hf : C ∩ (S₁ ∪ S₂) = C.filter fun i => i ∈ S₁ ∪ S₂ := by ext; simp
    rw [hf, Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S₁ ∪ S₂
    · rw [if_pos hi]
      rcases Finset.mem_union.1 hi with h4 | h4
      · have h5 : insert i D₁ ⊆ S₁ ∧ D₂ ⊆ S₂ ∧ r := ⟨Finset.insert_subset h4 h1, h2, h3⟩
        rw [if_pos h5]
        exact le_self_add
      · have h5 : D₁ ⊆ S₁ ∧ insert i D₂ ⊆ S₂ ∧ r := ⟨h1, Finset.insert_subset h4 h2, h3⟩
        rw [if_pos h5]
        exact le_add_self
    · rw [if_neg hi]; exact zero_le
  · rw [mul_zero]; exact zero_le

open Classical in
theorem sum_meet_le_aux {G : Finset ι} {PP : Finset (Finset ι)} {U₁ U₂ : Finset ι → ℝ≥0∞}
    {q Z₁ Z₂ : ℝ≥0∞} (h₁ : ∀ D ⊆ G, ∑ S ∈ PP with D ⊆ S, U₁ S ≤ q ^ D.card * Z₁)
    (h₂ : ∀ D ⊆ G, ∑ S ∈ PP with D ⊆ S, U₂ S ≤ q ^ D.card * Z₂) {C : κ → Finset ι}
    (W : Finset κ) : (∀ x ∈ W, C x ⊆ G) → (∀ x ∈ W, 0 < (C x).card) →
      (∀ x ∈ W, ∀ x' ∈ W, x ≠ x' → Disjoint (C x) (C x')) → ∀ D₁ ⊆ G, ∀ D₂ ⊆ G,
      (∀ x ∈ W, Disjoint (C x) D₁) → (∀ x ∈ W, Disjoint (C x) D₂) →
      ∑ S₁ ∈ PP, ∑ S₂ ∈ PP, (if D₁ ⊆ S₁ ∧ D₂ ⊆ S₂ ∧ ∀ x ∈ W, (C x).card ≤ 2 * (C x ∩ (S₁ ∪ S₂)).card then
        U₁ S₁ * U₂ S₂ else 0) ≤ (4 * q) ^ W.card * (q ^ (D₁.card + D₂.card) * (Z₁ * Z₂)) := by
  induction W using Finset.induction_on with
  | empty =>
    intro _ _ _ D₁ hD₁ D₂ hD₂ _ _
    have h3 : ∑ S₁ ∈ PP, ∑ S₂ ∈ PP, (if D₁ ⊆ S₁ ∧ D₂ ⊆ S₂ ∧
        ∀ x ∈ (∅ : Finset κ), (C x).card ≤ 2 * (C x ∩ (S₁ ∪ S₂)).card then U₁ S₁ * U₂ S₂ else 0) =
        (∑ S ∈ PP with D₁ ⊆ S, U₁ S) * ∑ S ∈ PP with D₂ ⊆ S, U₂ S := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun S₂ _ => ?_
      by_cases h4 : D₁ ⊆ S₁ <;> by_cases h5 : D₂ ⊆ S₂ <;> simp [h4, h5]
    rw [h3, Finset.card_empty, pow_zero, one_mul]
    refine (mul_le_mul' (h₁ D₁ hD₁) (h₂ D₂ hD₂)).trans_eq ?_
    rw [pow_add]; ring
  | insert x W hx ih =>
    intro hG hK hd D₁ hD₁ D₂ hD₂ hC₁ hC₂
    have hxG := hG x (Finset.mem_insert_self _ _)
    have ih' := ih (fun x' hx' => hG x' (Finset.mem_insert_of_mem hx'))
      (fun x' hx' => hK x' (Finset.mem_insert_of_mem hx'))
      fun x' hx' x'' hx'' => hd x' (Finset.mem_insert_of_mem hx') x'' (Finset.mem_insert_of_mem hx'')
    set B : ℝ≥0∞ := (4 * q) ^ W.card * (q ^ (D₁.card + D₂.card + 1) * (Z₁ * Z₂)) with hB
    set r : Finset ι → Finset ι → Prop := fun S₁ S₂ => ∀ x ∈ W, (C x).card ≤ 2 * (C x ∩ (S₁ ∪ S₂)).card with hr
    have hne : ∀ i ∈ C x, ∀ x' ∈ W, i ∉ C x' := fun i hi x' hx' hi' =>
      Finset.disjoint_left.1 (hd x (Finset.mem_insert_self _ _) x' (Finset.mem_insert_of_mem hx')
        (by rintro rfl; exact hx hx')) hi hi'
    have h4 : ∀ i ∈ C x, ∑ S₁ ∈ PP, ∑ S₂ ∈ PP,
        (if insert i D₁ ⊆ S₁ ∧ D₂ ⊆ S₂ ∧ r S₁ S₂ then U₁ S₁ * U₂ S₂ else 0) ≤ B := by
      intro i hi
      refine (ih' (insert i D₁) (Finset.insert_subset (hxG hi) hD₁) D₂ hD₂ (fun x' hx' => ?_)
        fun x' hx' => hC₂ x' (Finset.mem_insert_of_mem hx')).trans_eq ?_
      · exact Finset.disjoint_insert_right.2 ⟨hne i hi x' hx', hC₁ x' (Finset.mem_insert_of_mem hx')⟩
      · rw [Finset.card_insert_of_notMem
          (Finset.disjoint_left.1 (hC₁ x (Finset.mem_insert_self _ _)) hi), hB]
        congr 3; ring
    have h5 : ∀ i ∈ C x, ∑ S₁ ∈ PP, ∑ S₂ ∈ PP,
        (if D₁ ⊆ S₁ ∧ insert i D₂ ⊆ S₂ ∧ r S₁ S₂ then U₁ S₁ * U₂ S₂ else 0) ≤ B := by
      intro i hi
      refine (ih' D₁ hD₁ (insert i D₂) (Finset.insert_subset (hxG hi) hD₂)
        (fun x' hx' => hC₁ x' (Finset.mem_insert_of_mem hx')) fun x' hx' => ?_).trans_eq ?_
      · exact Finset.disjoint_insert_right.2 ⟨hne i hi x' hx', hC₂ x' (Finset.mem_insert_of_mem hx')⟩
      · rw [Finset.card_insert_of_notMem
          (Finset.disjoint_left.1 (hC₂ x (Finset.mem_insert_self _ _)) hi), hB]
        congr 3
    have hn : ((C x).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hK x (Finset.mem_insert_self _ _)).ne'
    refine (ENNReal.mul_le_mul_iff_right hn (ENNReal.natCast_ne_top _)).mp ?_
    calc ((C x).card : ℝ≥0∞) * ∑ S₁ ∈ PP, ∑ S₂ ∈ PP, (if D₁ ⊆ S₁ ∧ D₂ ⊆ S₂ ∧ ∀ x' ∈ insert x W, (C x').card ≤ 2 * (C x' ∩ (S₁ ∪ S₂)).card then
          U₁ S₁ * U₂ S₂ else 0) ≤ 2 * ∑ S₁ ∈ PP, ∑ S₂ ∈ PP, ∑ i ∈ C x,
          ((if insert i D₁ ⊆ S₁ ∧ D₂ ⊆ S₂ ∧ r S₁ S₂ then U₁ S₁ * U₂ S₂ else 0) +
            if D₁ ⊆ S₁ ∧ insert i D₂ ⊆ S₂ ∧ r S₁ S₂ then U₁ S₁ * U₂ S₂ else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          simp_rw [Finset.mul_sum (s := PP)]
          refine Finset.sum_le_sum fun S₁ _ => Finset.sum_le_sum fun S₂ _ =>
            meet_le_sum (C := C x) (D₁ := D₁) (D₂ := D₂) (r := r S₁ S₂)
              (p := D₁ ⊆ S₁ ∧ D₂ ⊆ S₂ ∧ ∀ x' ∈ insert x W, (C x').card ≤ 2 * (C x' ∩ (S₁ ∪ S₂)).card) _ ?_
          rintro ⟨h6, h7, h8⟩
          exact ⟨⟨h6, h7, fun x' hx' => h8 x' (Finset.mem_insert_of_mem hx')⟩,
            h8 x (Finset.mem_insert_self _ _)⟩
      _ = 2 * ∑ i ∈ C x, (∑ S₁ ∈ PP, ∑ S₂ ∈ PP,
            (if insert i D₁ ⊆ S₁ ∧ D₂ ⊆ S₂ ∧ r S₁ S₂ then U₁ S₁ * U₂ S₂ else 0) +
          ∑ S₁ ∈ PP, ∑ S₂ ∈ PP,
            if D₁ ⊆ S₁ ∧ insert i D₂ ⊆ S₂ ∧ r S₁ S₂ then U₁ S₁ * U₂ S₂ else 0) := by
          apply congrArg (2 * ·)
          simp_rw [← Finset.sum_add_distrib]
          symm
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun S₁ _ => Finset.sum_comm
      _ ≤ 2 * ∑ i ∈ C x, (B + B) := mul_le_mul_right
        (Finset.sum_le_sum fun i hi => add_le_add (h4 i hi) (h5 i hi)) _
      _ = 2 * ((C x).card * (B + B)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by
          rw [Finset.card_insert_of_notMem hx, hB, pow_succ, pow_succ]
          ring

open Classical in
/-- **A union bound.** -/
theorem sum_meet_le {G : Finset ι} {PP : Finset (Finset ι)} {U₁ U₂ : Finset ι → ℝ≥0∞}
    {q Z₁ Z₂ : ℝ≥0∞} (h₁ : ∀ D ⊆ G, ∑ S ∈ PP with D ⊆ S, U₁ S ≤ q ^ D.card * Z₁)
    (h₂ : ∀ D ⊆ G, ∑ S ∈ PP with D ⊆ S, U₂ S ≤ q ^ D.card * Z₂) {C : κ → Finset ι}
    (W : Finset κ) (hG : ∀ x ∈ W, C x ⊆ G) (hK : ∀ x ∈ W, 0 < (C x).card)
    (hd : ∀ x ∈ W, ∀ x' ∈ W, x ≠ x' → Disjoint (C x) (C x')) :
    ∑ S₁ ∈ PP, ∑ S₂ ∈ PP, (if ∀ x ∈ W, (C x).card ≤ 2 * (C x ∩ (S₁ ∪ S₂)).card then U₁ S₁ * U₂ S₂ else 0) ≤
      (4 * q) ^ W.card * (Z₁ * Z₂) := by
  have h := sum_meet_le_aux h₁ h₂ W hG hK hd ∅ (Finset.empty_subset _) ∅ (Finset.empty_subset _)
    (fun _ _ => Finset.disjoint_empty_right _) fun _ _ => Finset.disjoint_empty_right _
  simpa using h

end BoseGas2D.Gas.Survive
