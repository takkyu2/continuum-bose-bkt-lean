module

public import Bulk.EwensGap
public import Bulk.FlockUniform

/-! # First returns on sampled labels and right transpositions of the actual permutation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Ewens
open Wire Classical Finset Function
open BoseGas2D.Gas (orbit)

variable {J ι V : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] {n k : ℕ} {a b : J} {s : J → ι} {p q : ι → ℝ}
    {w w' : J → ι → ℝ} {u : ι → V} {π : Perm ι} {θ β δ ε r c M : ℝ}

open Flock

def reference (F : RelationTest J) := avg (flat (Perm J)) fun σ => F σ.SameCycle

lemma ref_mem {F : RelationTest J} (hF : Bounded F) :
    0 ≤ reference F ∧ reference F ≤ 1 :=
  ⟨(flat_unit _).nonneg fun _ => (hF _).1,(flat_unit _).bound fun _ => (hF _).2⟩

def readBack (π : Perm ι) (hs : Injective s) := (order_exists π⁻¹ hs).choose

omit [DecidableEq J] in
lemma reads (π : Perm ι) (hs : Injective s) : Reads π⁻¹ s (readBack π hs) :=
  (order_exists π⁻¹ hs).choose_spec

omit [Fintype ι] in
lemma flip (hs : Injective s) (a b : J) :
    turn hs (swap a b) = swap (s a) (s b) := by
  ext i
  by_cases h : i ∈ pins s
  · obtain ⟨c,_,rfl⟩ := mem_image.mp h
    rw [turn_label]
    by_cases hca : c = a
    · simp [hca]
    by_cases hcb : c = b
    · simp [hcb]
    rw [swap_apply_of_ne_of_ne hca hcb,
      swap_apply_of_ne_of_ne (hs.ne hca) (hs.ne hcb)]
  rw [turn_off hs _ _ h,swap_apply_of_ne_of_ne]
  · exact fun e => h (e.symm ▸ on_pin s a)
  · exact fun e => h (e.symm ▸ on_pin s b)

lemma read_swap (π : Perm ι) (hs : Injective s) (a b : J) :
    readBack (π * swap (s a) (s b)) hs = swap a b * readBack π hs := by
  have h := (reads π hs).turn hs (swap a b)
  rw [flip] at h
  exact (reads _ hs).unique (by rw [mul_inv_rev,swap_inv];exact h) hs

def shifted (F : RelationTest J) (σ : Perm J) (π : Perm ι) (s : J → ι) :=
  if hs : Injective s then F (σ * readBack π hs).SameCycle else 0

omit [DecidableEq J] in
lemma shifted_mem {F : RelationTest J} (hF : Bounded F) (σ : Perm J) (π : Perm ι) (s : J → ι) :
    0 ≤ shifted F σ π s ∧ shifted F σ π s ≤ 1 := by
  unfold shifted
  split
  · exact hF _
  norm_num

lemma start (F : RelationTest J) (π : Perm ι) (hs : Injective s) :
    shifted F 1 π s = observe F π s := by
  rw [shifted,dite_eq_left hs,one_mul,observe]
  apply congrArg F
  funext a b
  rw [← (show π⁻¹.SameCycle (s a) (s b) ↔ π.SameCycle (s a) (s b) from Perm.sameCycle_inv)]
  exact propext ⟨(reads π hs).link,(reads π hs).reflect hs⟩

lemma exchange (F : RelationTest J) (σ : Perm J) (π : Perm ι) (s : J → ι) (a b : J) :
    shifted F σ (π * swap (s a) (s b)) s = shifted F (σ * swap a b) π s := by
  unfold shifted
  split
  · rw [read_swap,mul_assoc]
  rfl

lemma finish {F : RelationTest J} (hF : Bounded F) (π : Perm ι) (s : J → ι) :
    avg (flat (Perm J)) (fun σ => shifted F σ π s) ≤ reference F := by
  by_cases hs : Injective s
  · simp only [avg,shifted,dite_eq_left hs,flat,reference,← mul_sum]
    exact le_of_eq (congrArg _ (Equiv.sum_comp (Equiv.mulRight (readBack π hs))
      (fun σ => F σ.SameCycle)))
  simp only [shifted,dite_eq_right hs,avg_zero]
  exact (ref_mem hF).1

end Bulk.Ewens
