module

public import Bulk.WireSwitch

/-! # A determinant detects precisely whether every cycle carries a pin -/

@[expose] public section
noncomputable section

open Equiv Matrix
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Each cycle hits a prescribed edge, including cycles of length one. -/
def Covered (π : Perm ι) (P : Finset ι) : Prop :=
  ∀ i, ∃ j ∈ P, π.SameCycle i j

def Free (π : Perm ι) (P : Finset ι) (i : ι) : Prop :=
  ∀ j ∈ P, ¬π.SameCycle i j

omit [Fintype ι] [DecidableEq ι] in
lemma not_covered {π : Perm ι} {P : Finset ι} :
    ¬Covered π P ↔ ∃ i, Free π P i := by
  simp [Covered, Free]

lemma propagate {π : Perm ι} {a b : ι} (hab : π.SameCycle a b)
    {p : ι → Prop} (ha : p a) (h : ∀ i, p i → p (π i)) : p b := by
  obtain ⟨k,_,_,rfl⟩ := Perm.SameCycle.exists_pow_eq π hab
  have hp (n : ℕ) : p ((π^n) a) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ',Perm.mul_apply]; exact h _ ih
  exact hp _

lemma Free.test {π : Perm ι} {P : Finset ι} {a : ι} (ha : Free π P a) :
    ∃ x : ι → ℝ, x a = 1 ∧ (∀ i, ¬π.SameCycle a i → x i = 0) ∧ cut π P *ᵥ x = 0 := by
  classical
  refine ⟨fun i => if π.SameCycle a i then 1 else 0, ite_eq_left .rfl, fun i hi => ite_eq_right hi, ?_⟩
  funext i
  by_cases h : i ∈ P
  · simp [h,ha i h]
  · simp [h,Perm.sameCycle_apply_right]

lemma det_zero {π : Perm ι} {P : Finset ι} (h : ¬Covered π P) : (cut π P).det = 0 := by
  obtain ⟨a,ha⟩ := not_covered.mp h
  obtain ⟨x,hx,_,hu⟩ := ha.test
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨x,?_,hu⟩
  intro he
  simp [he] at hx

lemma det_one {π : Perm ι} {P : Finset ι} (h : Covered π P) : (cut π P).det = 1 := by
  have fix (i : ι) (hi : π i = i) : i ∈ P := by
    obtain ⟨j,hj,hij⟩ := h i
    have : j = i := propagate hij (p := fun k => k = i) rfl (by rintro _ rfl; exact hi)
    exact this ▸ hj
  rw [Matrix.det_apply', Finset.sum_eq_single_of_mem (1 : Perm ι) (Finset.mem_univ _)]
  · have hd (i : ι) : cut π P i i = 1 := by
      by_cases hi : π i = i
      · simp [cut,follow,fix i hi]
      · simp [cut,follow,hi]
    simp [hd]
  · intro σ _ hσ
    suffices ∏ i, cut π P (σ i) i = 0 by rw [this,mul_zero]
    by_contra hprod
    have step (i : ι) (hi : σ i ≠ i) : i ∉ P ∧ σ (π i) ≠ π i := by
      have hcol : cut π P (σ (σ.symm i)) (σ.symm i) ≠ 0 :=
        (Finset.prod_ne_zero_iff.mp hprod) _ (Finset.mem_univ _)
      have hd : i ≠ σ.symm i := fun e => hi (by rw [e,σ.apply_symm_apply,← e])
      rw [σ.apply_symm_apply] at hcol
      have he : i ∉ P ∧ π i = σ.symm i := by
        simp [cut,follow,hd] at hcol
        grind
      rw [he.2,σ.apply_symm_apply]
      exact ⟨he.1,hd⟩
    apply hσ
    ext i
    by_contra hi
    change σ i ≠ i at hi
    obtain ⟨j,hj,hij⟩ := h i
    exact (step j (propagate hij (p := fun k => σ k ≠ k) hi (fun k hk => (step k hk).2))).1 hj

lemma diag (π : Perm ι) (P : Finset ι) (i : ι) :
    (cut π P).adjugate i i = (cut π (insert i P)).det := by
  rw [Matrix.adjugate_apply]
  congr 1
  apply Matrix.ext
  intro j k
  by_cases h : j = i
  · subst j; simp [cut,follow,Pi.single_apply,Matrix.one_apply,eq_comm]
  · simp [cut,follow,h]

end Bulk.Wire
