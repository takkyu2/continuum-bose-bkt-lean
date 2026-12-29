module

public import Mathlib

/-! # Rank-one changes of a cut permutation matrix -/

@[expose] public section
noncomputable section

open Equiv Matrix
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A pin cuts the step immediately after that edge. -/
def follow (π : Perm ι) (P : Finset ι) : Matrix ι ι ℝ :=
  of fun i j => if i ∈ P then 0 else if π i = j then 1 else 0

def cut (π : Perm ι) (P : Finset ι) : Matrix ι ι ℝ := 1 - follow π P

@[simp] theorem follow_vec (π : Perm ι) (P : Finset ι) (x : ι → ℝ) (i : ι) :
    (follow π P *ᵥ x) i = if i ∈ P then 0 else x (π i) := by
  by_cases h : i ∈ P <;> simp [follow,mulVec,dotProduct,h]

@[simp] theorem cut_vec (π : Perm ι) (P : Finset ι) (x : ι → ℝ) (i : ι) :
    (cut π P *ᵥ x) i = x i - if i ∈ P then 0 else x (π i) := by
  simp [cut,sub_mulVec]

def kick (j k : ι) : ι → ℝ := Pi.single j 1 - Pi.single k 1

omit [Fintype ι] in
lemma kick_apply (j k l : ι) :
    kick j k l = (if l = j then (1:ℝ) else 0) - (if l = k then 1 else 0) := by
  simp [kick,Pi.single_apply,eq_comm]

omit [Fintype ι] in
lemma kick_swap (j k l : ι) : kick j k (Equiv.swap j k l) = -kick j k l := by
  simp only [kick_apply,Equiv.swap_apply_def]
  split_ifs <;> grind

/-- A swap of successors changes the cut matrix by a rank-one matrix. -/
lemma switch (π : Perm ι) (P : Finset ι) (j k : ι) :
    cut (Equiv.swap j k * π) P =
      cut π P + vecMulVec (follow π P *ᵥ kick j k) (kick j k) := by
  apply Matrix.ext
  intro i l
  simp only [Matrix.add_apply,vecMulVec_apply,follow_vec,kick_apply]
  simp only [cut,follow,Matrix.sub_apply,of_apply,Perm.mul_apply,Equiv.swap_apply_def]
  split_ifs <;> grind

lemma switch_neg (π : Perm ι) (P : Finset ι) (j k : ι) :
    follow (Equiv.swap j k * π) P *ᵥ kick j k = -(follow π P *ᵥ kick j k) := by
  funext i
  by_cases h : i ∈ P <;> simp [kick_swap,h]

private lemma replace_one (M : Matrix ι ι ℝ) (u : ι → ℝ) (i j : ι) (c : ℝ) :
    ((M.updateCol j (fun l => M l j + c * u l)).updateCol i u).det =
      (M.updateCol i u).det := by
  by_cases h : j = i
  · subst j; simp
  convert (M.updateCol i u).det_updateCol_add_smul_self h c using 2
  apply Matrix.ext
  intro a b
  simp only [updateCol_apply,smul_eq_mul]
  split_ifs <;> grind

lemma cramer_update (M : Matrix ι ι ℝ) (u : ι → ℝ) (j k : ι) :
    (M + vecMulVec u (kick j k)).cramer u = M.cramer u := by
  by_cases h : j = k
  · subst j; simp [kick]
  let A := M.updateCol j fun l => M l j + 1 * u l
  have eq : M + vecMulVec u (kick j k) =
      A.updateCol k (fun l => A l k + (-1) * u l) := by
    apply Matrix.ext
    intro a b
    simp only [A,updateCol_apply,Matrix.add_apply,vecMulVec_apply,kick_apply]
    split_ifs <;> first | ring1 | grind
  funext i
  rw [eq,cramer_apply,cramer_apply,replace_one]
  exact replace_one M u i j 1

theorem cancel (π : Perm ι) (P : Finset ι) (j k : ι) :
    (cut (Equiv.swap j k * π) P).cramer (follow (Equiv.swap j k * π) P *ᵥ kick j k) =
      -(cut π P).cramer (follow π P *ᵥ kick j k) := by
  rw [switch,switch_neg,map_neg,cramer_update]

end Bulk.Wire
