module

public import Bulk.NetRecover

/-! # A change in the number of retained labels is paid locally or by an ancestor -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


variable {d : ℕ} {z : Point} {π : Perm ι}

def fresh (P : Finset ι) (π : Perm ι) (i : ι) := mark (i ∉ active π P)

lemma fresh_test (P : Finset ι) : CycleTest (fresh P) := by
  constructor
  · intro π i
    simp only [fresh,stable_active π P i]
  · intro π i
    rw [fresh,abs_of_nonneg (mark_nn _)]
    exact mark_le _

lemma debit_gain (G : Network ι V b m) (T P : Finset ι)
    (ho : pane G T j x d y ⊆ active π P) (hz : z ∈ descend b d y) :
    (if z ∈ retained G T j x then debit G T (fun _ => 1) z else 0) ≤
      (if z ∈ retained G (active π P) j x then debit G (active π P) (fun _ => 1) z else 0) +
        32*m * mark (lossAt G P j x d z π) := by
  have h1 := debit_nn G (active π P) (u := fun _ => 1) (fun _ => zero_le_one) z
  have h2 := mul_nonneg (by positivity : 0 ≤ 32*(m:ℝ)) (mark_nn (lossAt G P j x d z π))
  by_cases ht : z ∈ retained G T j x
  · rw [ite_eq_left ht]
    by_cases hr : z ∈ retained G (active π P) j x
    · rw [ite_eq_left hr]
      exact (debit_recover ht hz ho).trans (le_add_of_nonneg_right h2)
    · rw [ite_eq_right hr,mark_true (recover_loss ht hz ho hr),zero_add,mul_one]
      exact debit_le _ _ (fun _ => le_rfl) _
  · rw [ite_eq_right ht]
    exact add_nonneg (by split <;> simp [h1]) h2

lemma local_gain (G : Network ι V b m) (T P : Finset ι) (π : Perm ι)
    (j : ℕ) (x : Point) (d : ℕ) (y : Point) :
    ((pane G T j x d y).card:ℝ) ≤ (pane G (active π P) j x d y).card +
      cap b m d * (∑ i ∈ pane G T j x d y, fresh P π i) +
      32*m * ∑ z ∈ descend b d y, mark (lossAt G P j x d z π) := by
  have hc := pane_card G T j x d y
  have hf (i : ι) (_ : i ∈ pane G T j x d y) : 0 ≤ fresh P π i := mark_nn _
  by_cases ho : pane G T j x d y ⊆ active π P
  · have h := Finset.sum_le_sum (fun _ hz => debit_gain G T P ho hz)
    rw [Finset.sum_add_distrib,pane_debit,pane_debit,← Finset.mul_sum,
      Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at h
    exact h.trans (add_le_add (le_add_of_nonneg_right
      (mul_nonneg ((Nat.cast_nonneg _).trans hc) (Finset.sum_nonneg hf))) le_rfl)
  · obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp ho
    have h1 := Finset.single_le_sum hf hi
    rw [fresh,mark_true hn] at h1
    exact (hc.trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans hc) h1)).trans
      (le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mark_nn _))))

lemma window_gain (G : Network ι V b m) (T P : Finset ι) (π : Perm ι)
    (j : ℕ) (x : Point) (hd : d ≤ k) (y : Point) :
    ((pane G T j x k y).card:ℝ) ≤ (pane G (active π P) j x k y).card +
      cap b m d * (∑ i ∈ pane G T j x k y, fresh P π i) +
      32*m * ∑ z ∈ descend b k y, mark (lossAt G P j x d z π) := by
  obtain ⟨l,e⟩ := Nat.exists_eq_add_of_le hd
  rw [add_comm] at e
  subst k
  have h := Finset.sum_le_sum (fun u (_ : u ∈ descend b l y) => local_gain G T P π j x d u)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,split_card,split_card,← Finset.mul_sum,
    pane_split,← Finset.mul_sum,← sum_split] at h
  exact h

end Bulk.Net
