module

public import Bulk.WireCompare

/-! # The mean of any one outgoing arc -/

@[expose] public section
noncomputable section

open Equiv Matrix
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {π : Perm ι} {P : Finset ι} {p : ι}

lemma Covered.solve (h : Covered π P) (x : ι → ℝ) :
    cut π P *ᵥ suffix π P x = x := by
  rw [suffix,cramer_eq_adjugate_mulVec,mulVec_mulVec,mul_adjugate,det_one h,one_smul,one_mulVec]

lemma erase_mul (π : Perm ι) (hp : p ∈ P) (y : ι → ℝ) :
    cut π (P.erase p) *ᵥ y = cut π P *ᵥ y - y (π p) • Pi.single p 1 := by
  funext i
  simp only [cut_vec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,Finset.mem_erase]
  by_cases hi : i = p
  · subst i; simp [hp]
  · simp [hi]

lemma erase_identity (π : Perm ι) (hp : p ∈ P) (x : ι → ℝ) :
    (cut π (P.erase p)).cramer x p =
      (cut π (P.erase p)).det * x p + suffix π P x (π p) := by
  let Q := P.erase p
  by_cases h : Covered π P
  · have hd : (cut π Q).adjugate p p = 1 := by
      rw [diag,show insert p Q = P from Finset.insert_erase hp,det_one h]
    have hu := congrFun (congrArg (fun z => (cut π Q).adjugate *ᵥ z)
      (erase_mul π hp (suffix π P x))) p
    simp only [h.solve x,mulVec_sub,mulVec_smul,mulVec_single_one,
      Pi.sub_apply,Pi.smul_apply,col_apply,show P.erase p = Q from rfl] at hu
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,hd] at hu
    have ht : suffix π P x p = x p := by simpa [hp] using h.recurrence x p
    rw [cramer_eq_adjugate_mulVec]
    simp only [Pi.smul_apply,smul_eq_mul,ht,mul_one] at hu
    change ((cut π Q).adjugate *ᵥ x) p = (cut π Q).det * x p + _
    linarith
  · obtain ⟨a,ha⟩ := not_covered.mp h
    have ha' : Free π (P.erase p) a := fun i hi => ha i (Finset.mem_of_mem_erase hi)
    have he (i : ι) := ha'.row p i (ha p hp)
    have ht (i : ι) := ha.row (π p) i (by simpa using ha p hp)
    simp [suffix,cramer_eq_adjugate_mulVec,mulVec,dotProduct,he,ht,ha'.det]

variable {V : Type*} {v : ι → V} {w : Perm ι → ℝ} {x : ι → ℝ}

open Classical in
theorem UniformAt.one_arc (hw : UniformAt v w) (hx : Centered v x) (hp : p ∈ P) :
    (∑ π, if Covered π P then w π * suffix π P x (π p) else 0) = 0 := by
  have he := hw.mean hx (P.erase p) p
  simp_rw [fun π => erase_identity π hp x,mul_add,← mul_assoc] at he
  rw [Finset.sum_add_distrib,add_eq_left] at he
  refine Eq.trans (Finset.sum_congr rfl fun π _ => ?_) he
  split_ifs with h
  · rfl
  · obtain ⟨a,ha⟩ := not_covered.mp h
    have ht (i : ι) := ha.row (π p) i (by simpa using ha p hp)
    simp [suffix,cramer_eq_adjugate_mulVec,mulVec,dotProduct,ht]

end Bulk.Wire
