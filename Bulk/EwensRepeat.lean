module

public import Bulk.EwensLaw

/-! # Conditioning two coordinates and bounding collisions with replacement -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Ewens
open Wire Classical Finset Function
open BoseGas2D.Gas (orbit)

variable {J ι V : Type} [Fintype J] [DecidableEq J] [Fintype ι]
    [DecidableEq V] {n k : ℕ} {a b : J} {s : J → ι} {p q : ι → ℝ}
    {w w' : J → ι → ℝ} {u : ι → V} {π : Perm ι} {θ β δ ε r c M : ℝ}

lemma insert_two (hp : UnitLaw p) (a b : J) (F : (J → ι) → ℝ) :
    avg p (fun i => avg p (fun j => avg (iid J p)
      (fun s => F (update (update s a i) b j)))) = avg (iid J p) F := by
  have h (i : ι) := interchange p (iid J p) (fun j s => F (update (update s a i) b j))
  simp_rw [h]
  rw [interchange p (iid J p),fresh_one hp a (fun s => avg p (fun j => F (update s b j))),
    fresh_one hp b F]

lemma pick_unit (u : ι → V) (i : ι) : UnitLaw (Half.pick u i) :=
  ⟨Half.pick_nn _ _,Half.pick_sum _ _⟩

lemma pick_bound (u : ι → V) (i j : ι) : Half.pick u i j ≤ Half.pick u i i := by
  by_cases he : u i = u j
  · simp [Half.pick,he]
  rw [show Half.pick u i j = 0 from ite_eq_right he]
  exact Half.pick_nn _ _ _

lemma collision (hp : UnitLaw p) (hp' : ∀ i, p i ≤ r) (a b : J) :
    chance (iid J p) (fun s => a ≠ b ∧ s a = s b) ≤ r := by
  unfold chance
  rw [← fresh_one hp a]
  refine (iid_unit J hp).bound fun s => ?_
  by_cases he : a = b
  · simp only [he,ne_eq,not_true_eq_false,false_and,mark_false (not_false),avg_zero]
    exact (hp.nn (s a)).trans (hp' _)
  simp only [update_self,update_of_ne (Ne.symm he),and_iff_right he,avg,mark]
  simpa using hp' (s b)

lemma repeats (J : Type) [Fintype J] [DecidableEq J] (hp : UnitLaw p) (hp' : ∀ i, p i ≤ r) :
    chance (iid J p) (fun s => ¬ Injective s) ≤ (Fintype.card J:ℝ)^2 * r := by
  let E (z : J × J) (s : J → ι) := z.1 ≠ z.2 ∧ s z.1 = s z.2
  refine ((iid_unit J hp).union_est (s:=univ) E ?_).trans
    ((sum_le_sum (g:=fun _ => r) fun x _ => collision hp hp' x.1 x.2).trans_eq ?_)
  · intro s hs
    unfold Injective at hs
    push Not at hs
    obtain ⟨a,b,he,hne⟩ := hs
    exact ⟨(a,b),mem_univ _,hne,he⟩
  simp [sq]

end Bulk.Ewens
