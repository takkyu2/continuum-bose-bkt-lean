module

public import Bulk.LaneDrop

/-! # Joint loss after the positive expansion, without assuming independent sites -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lane
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}


variable [Fintype ι] [DecidableEq ι] {P : Point → Finset ι} {W : Finset Point}
    {I : Finset ι} {w : Finset ι → ℝ≥0∞}

lemma charge (c : ℕ) (h : ∀ A : Finset ι, ∑ S : Finset ι with A ⊆ S, w S ≤ K^A.card * V)
    (hp : ∀ z ∈ W, ∀ t ∈ W, z ≠ t → Disjoint (P z) (P t))
    (hi : ∀ z ∈ W, Disjoint I (P z)) :
    ∑ S, claim c P w W I S ≤
      due (c*K) (fun z => (P z).card < c) W * (K^I.card * V) := by
  induction W using Finset.induction_on generalizing I with
  | empty =>
    simpa [claim,due,sum_filter] using h I
  | @insert z W hz ih =>
    have hp' : ∀ t ∈ W, ∀ u ∈ W, t ≠ u → Disjoint (P t) (P u) :=
      fun t ht u hu => hp _ (mem_insert_of_mem ht) _ (mem_insert_of_mem hu)
    have hi' : ∀ t ∈ W, Disjoint I (P t) := fun _ ht => hi _ (mem_insert_of_mem ht)
    rw [due,prod_insert hz]
    by_cases he : (P z).card < c
    · rw [ite_eq_left he,one_mul]
      refine le_trans (sum_le_sum fun S _ => ?_) (ih hp' hi')
      unfold claim
      split
      · rename_i hS
        rw [ite_eq_left (show I ⊆ S ∧ ∀ t ∈ W, Drop c P S t from
          ⟨hS.1,fun _ ht => hS.2 _ (mem_insert_of_mem ht)⟩)]
      exact bot_le
    rw [ite_eq_right he]
    obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq (not_lt.mp he)
    refine le_trans (sum_le_sum fun S _ => require_hit w W I S hJ hc) ?_
    rw [sum_comm]
    let R := due (c*K) (fun z => (P z).card < c) W
    refine le_trans (b:=∑ _i ∈ J, R * (K^(I.card+1) * V)) (sum_le_sum fun i hii => ?_) ?_
    · have hu : i ∉ I := fun hx => disjoint_left.mp (hi z (mem_insert_self ..)) hx (hJ hii)
      have hs (t : Point) (ht : t ∈ W) : Disjoint (insert i I) (P t) := by
        rw [disjoint_insert_left]
        exact ⟨disjoint_left.mp (hp z (mem_insert_self ..) t (mem_insert_of_mem ht)
          (fun e => hz (e.symm ▸ ht))) (hJ hii),hi' t ht⟩
      simpa only [card_insert_of_notMem hu] using ih hp' hs
    rw [sum_const,hc,nsmul_eq_mul,pow_succ]
    change _ ≤ ↑c*K*R*(K^I.card * V)
    exact le_of_eq (by ac_rfl)

end Bulk.Lane
