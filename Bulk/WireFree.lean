module

public import Bulk.WireAcyclic

/-! # The contribution of a cycle through none of the pins -/

@[expose] public section
noncomputable section

open Equiv Matrix
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {π : Perm ι} {P : Finset ι} {a : ι}

lemma Free.det (ha : Free π P a) : (cut π P).det = 0 :=
  det_zero (not_covered.mpr ⟨a,ha⟩)

lemma Free.step (ha : Free π P a) (i j : ι) :
    (cut π P).adjugate i (π j) = if j ∈ P then 0 else (cut π P).adjugate i j := by
  have h := (cut π P).adjugate_mul
  rw [ha.det,zero_smul] at h
  have ht : (cut π P).adjugate = (cut π P).adjugate * follow π P := by
    apply sub_eq_zero.mp
    nth_rw 1 [← Matrix.mul_one (cut π P).adjugate]
    rw [← Matrix.mul_sub]
    exact h
  conv => lhs; rw [ht]
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [follow]
  · intro k _ hk
    simp [follow,hk]

lemma Free.row (ha : Free π P a) (i j : ι) (hi : ¬π.SameCycle a i) :
    (cut π P).adjugate i j = 0 := by
  obtain ⟨x,hx,hc,hu⟩ := ha.test
  rw [Matrix.adjugate_apply]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨x,fun he => by simp [he] at hx,?_⟩
  funext k
  by_cases hk : k = j
  · subst k
    simp [mulVec,dotProduct,Pi.single_apply,hc i hi]
  · simpa only [mulVec,Matrix.updateRow_ne hk] using congrFun hu k

lemma Free.column (ha : Free π P a) (i j : ι) (hj : ¬π.SameCycle a j) :
    (cut π P).adjugate i j = 0 := by
  by_cases hc : Free π P j
  · have hzero (k : ι) : (cut π P).adjugate k j = 0 := by
      by_cases hk : π.SameCycle a k
      · exact hc.row k j (fun e => hj (hk.trans e.symm))
      · exact ha.row k j hk
    exact hzero i
  · unfold Free at hc
    push Not at hc
    obtain ⟨b,hb,he⟩ := hc
    exact propagate he.symm.apply_left (p := fun k => (cut π P).adjugate i k = 0)
      (by simp [ha.step i b,hb]) (fun k hk => by rw [ha.step,hk];simp)

open Classical in
theorem Free.adj (ha : Free π P a) (i j : ι) :
    (cut π P).adjugate i j =
      if π.SameCycle a i ∧ π.SameCycle a j then (cut π (insert a P)).det else 0 := by
  split_ifs with h
  · have hx := (cut π P).mul_adjugate
    rw [ha.det,zero_smul] at hx
    have hc : (cut π P).adjugate = follow π P * (cut π P).adjugate := by
      apply sub_eq_zero.mp
      nth_rw 1 [← Matrix.one_mul (cut π P).adjugate]
      rw [← Matrix.sub_mul]
      exact hx
    have h1 : (cut π P).adjugate i j = (cut π P).adjugate a j := by
      suffices ∀ k, π.SameCycle a k → (cut π P).adjugate k j = (cut π P).adjugate a j from
        this i h.1
      intro k hk
      refine (propagate hk (p := fun l => π.SameCycle a l ∧
         (cut π P).adjugate l j = (cut π P).adjugate a j) ⟨.rfl,rfl⟩ ?_).2
      rintro l ⟨hl,ht⟩
      have hp : l ∉ P := fun hp => ha l hp hl
      have e := congrArg (fun M : Matrix ι ι ℝ => M l j) hc
      simp [Matrix.mul_apply,follow,hp] at e
      exact ⟨hl.apply_right,e.symm.trans ht⟩
    rw [h1,← diag]
    refine (propagate h.2 (p := fun l => π.SameCycle a l ∧
       (cut π P).adjugate a l = (cut π P).adjugate a a) ⟨.rfl,rfl⟩ ?_).2
    rintro l ⟨hl,ht⟩
    have hp : l ∉ P := fun hp => ha l hp hl
    exact ⟨hl.apply_right,by rw [ha.step,ite_eq_right hp,ht]⟩
  · by_cases hi : π.SameCycle a i
    · exact ha.column _ _ (fun e => h ⟨hi,e⟩)
    · exact ha.row _ _ hi

open Classical in
theorem Free.pairing (ha : Free π P a) (x : ι → ℝ) :
    x ⬝ᵥ (cut π P).cramer x =
      (cut π (insert a P)).det * (∑ i, if π.SameCycle a i then x i else 0)^2 := by
  rw [cramer_eq_adjugate_mulVec]
  simp only [dotProduct,mulVec,ha.adj,pow_two,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> first | ring1 | grind

end Bulk.Wire
