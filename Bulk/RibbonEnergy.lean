module

public import Bulk.RibbonRefresh
public import BoseGas2D.Gas.LoopDefs

/-! # Removing interactions in an order and its reverse -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

variable {ι S : Type} [Fintype ι] [DecidableEq ι] {D U V : Finset ι}
  {E : S → S → ℝ}

def energy (E : S → S → ℝ) (U : Finset ι) (X : ι → S) :=
  (2:ℝ)⁻¹ * ∑ i, ∑ j, if i ≠ j ∧ i ∉ U ∧ j ∉ U then E (X i) (X j) else 0

def toll (E : S → S → ℝ) (D U : Finset ι) (X : ι → S) := energy E U X - energy E (U ∪ D) X

lemma energy_empty (E : S → S → ℝ) (X : ι → S) :
    energy E ∅ X = BoseGas2D.Gas.pairSum E X := by
  simp [energy,BoseGas2D.Gas.pairSum,ne_eq]

lemma toll_eq (E : S → S → ℝ) (D U : Finset ι) (X : ι → S) :
    toll E D U X = (2:ℝ)⁻¹ * ∑ i, ∑ j,
      if (i ≠ j ∧ i ∉ U ∧ j ∉ U) ∧ (i ∈ D ∨ j ∈ D) then E (X i) (X j) else 0 := by
  unfold toll energy
  rw [← mul_sub,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [mem_union]
  split_ifs <;> first | (solve | ring) | tauto

lemma energy_away (E : S → S → ℝ) (U : Finset ι) : away U (energy E U) := by
  intro X Y
  unfold energy
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rename_i h
    rw [reset_out h.2.1,reset_out h.2.2]
  rfl

lemma toll_away (E : S → S → ℝ) (D U : Finset ι) : away U (toll E D U) :=
  fun X Y => congrArg₂ (· - ·) (energy_away E U X Y)
    ((energy_away E (U ∪ D)).mono subset_union_left X Y)

lemma energy_nn (h : ∀ x y, 0 ≤ E x y) (U : Finset ι) (X : ι → S) :
    0 ≤ energy E U X :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split <;> first | apply h | exact le_rfl)

lemma toll_nn (h : ∀ x y, 0 ≤ E x y) (D U : Finset ι) (X : ι → S) :
    0 ≤ toll E D U X := by
  rw [toll_eq]
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split <;> first | apply h | exact le_rfl)

/-- Each pair charged at the current block survives in at least one of the two orders. -/
lemma toll_le (h : ∀ x y, 0 ≤ E x y) (hd : Disjoint D U) (he : Disjoint D V)
    (hu : Disjoint U V) (X : ι → S) : toll E D ∅ X ≤ toll E D U X + toll E D V X := by
  rw [toll_eq,toll_eq,toll_eq,← mul_add,← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hh := h (X i) (X j)
  have hw (i : ι) (hi : i ∈ D) : i ∉ U ∧ i ∉ V :=
    ⟨disjoint_left.mp hd hi,disjoint_left.mp he hi⟩
  have hr (i : ι) (hi : i ∈ U) : i ∉ V := disjoint_left.mp hu hi
  let B := fun T : Finset ι => (i ≠ j ∧ i ∉ T ∧ j ∉ T) ∧ (i ∈ D ∨ j ∈ D)
  change (if B ∅ then _ else _) ≤ (if B U then _ else _) + (if B V then _ else _)
  have ht (T) : 0 ≤ (if B T then E (X i) (X j) else 0) := by split <;> first | assumption | rfl
  by_cases he : B ∅
  · have hx : B U ∨ B V := by
      rcases he.2 with hi|hj
      · obtain ⟨hi₁,hi₂⟩ := hw i hi
        by_cases hj : j ∈ U
        · exact .inr ⟨⟨he.1.1,hi₂,hr _ hj⟩,he.2⟩
        exact .inl ⟨⟨he.1.1,hi₁,hj⟩,he.2⟩
      obtain ⟨hj₁,hj₂⟩ := hw j hj
      by_cases hi : i ∈ U
      · exact .inr ⟨⟨he.1.1,hr _ hi,hj₂⟩,he.2⟩
      exact .inl ⟨⟨he.1.1,hi,hj₁⟩,he.2⟩
    rw [ite_eq_left he]
    rcases hx with hx|hx
    · rw [ite_eq_left hx]; exact le_add_of_nonneg_right (ht V)
    rw [ite_eq_left hx]; exact le_add_of_nonneg_left (ht U)
  rw [ite_eq_right he]
  exact add_nonneg (ht U) (ht V)

lemma toll_exp_le (h : ∀ x y, 0 ≤ E x y) (hd : Disjoint D U) (he : Disjoint D V)
    (hu : Disjoint U V) (X : ι → S) :
    Real.exp (-toll E D U X) + Real.exp (-toll E D V X) ≤
      Real.exp (-toll E D ∅ X) + 1 := by
  have ht := Real.exp_le_exp.mpr (neg_le_neg (toll_le h hd he hu X))
  rw [neg_add,Real.exp_add] at ht
  have hw (U) : Real.exp (-toll E D U X) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (toll_nn h _ _ X))
  linarith [mul_nonneg (sub_nonneg.mpr (hw U)) (sub_nonneg.mpr (hw V))]

variable [MeasurableSpace S]

lemma energy_m (h : Measurable (Function.uncurry E)) (U : Finset ι) : Measurable (energy E U) := by
  unfold energy
  apply measurable_const.mul
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => by
    split_ifs
    · exact h.comp (f:=fun X : ι → S => (X i,X j)) (by fun_prop)
    exact measurable_const

lemma nice_energy (h : ∀ x y, 0 ≤ E x y) (hm : Measurable (Function.uncurry E)) (U : Finset ι) :
    Nice (fun X => Real.exp (-energy E U X)) :=
  Nice.of_nn (energy_m hm U).neg.exp (fun _ => (Real.exp_pos _).le) (C:=1)
    (fun X => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (energy_nn h U X)))

lemma nice_toll (h : ∀ x y, 0 ≤ E x y) (hm : Measurable (Function.uncurry E)) (D U : Finset ι) :
    Nice (fun X => Real.exp (-toll E D U X)) :=
  Nice.of_nn ((energy_m hm U).sub (energy_m hm (U ∪ D))).neg.exp
    (fun _ => (Real.exp_pos _).le) (C:=1)
    (fun X => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (toll_nn h _ _ X)))

end Bulk.Ribbon
