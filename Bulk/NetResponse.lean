module

public import Bulk.NetPrice
public import Bulk.WireDisintegrate

/-! # Averaging the absorption estimate over all exposures -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


variable {r K : ℕ} {B : Finset ι}

lemma Budget.response (hb : Budget b m a p q K) (ha : Anchor G j x K A B)
    (hB : B ⊆ P) (htp : T ⊆ P) (hs : S ⊆ sites G j x) (hS : Spaced b S)
    (hr : r ≤ 8) (ht : Pack G S r T) (hm : 0 < mass G.weight P R) :
    avg (slice G.weight P R) (returned P T) ≤
      T.card * (3*q + miss G j x A R / A.card) + r * miss G j x S R := by
  obtain ⟨φ,hf,he,hφ⟩ := bounded_return G hm htp
  obtain ⟨π,_,hπ⟩ := slice_witness hm
  have htr := htp.trans (active_eq_iff.mp hπ).1
  refine le_trans (le_of_eq ?_) (hb.pinned ha hB hs hS hr ht he hf)
  unfold returned
  rw [avg_sum _ T (fun i π => ink π P T i)]
  exact Finset.sum_congr rfl fun i hi => (hφ i (htr hi)).symm

lemma Budget.mean_return (hb : Budget b m a p q K) (ha : Anchor G j x K A B)
    (hB : B ⊆ P) (htp : T ⊆ P) (hs : S ⊆ sites G j x) (hS : Spaced b S)
    (hr : r ≤ 8) (ht : Pack G S r T) (h : Rare G (sites G j x) p P) :
    avg G.weight (returned P T) ≤ T.card * p^4 := by
  refine le_trans (slice_compare G.unit P (fun _ => returned P T)
    (fun R => T.card * (3*q + miss G j x A R / A.card) + r * miss G j x S R)
    (fun _ hm => hb.response ha hB htp hs hS hr ht hm)) ?_
  simp only [div_eq_mul_inv]
  rw [avg_add,avg_left,avg_left,avg_add,G.unit.const,avg_right,← div_eq_mul_inv]
  have hA : (0:ℝ) < A.card := by rw [ha.sample.2.2.1]; positivity
  have h1 : avg G.weight (fun π => miss G j x A (active π P)) / A.card ≤ 2*q :=
    (div_le_iff₀ hA).mpr ((h.expect_miss hb ha.on).trans (le_of_eq (mul_comm _ _)))
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl h1)
    (Nat.cast_nonneg T.card)) (mul_le_mul_of_nonneg_left (h.expect_miss hb hs)
    (Nat.cast_nonneg r))) ?_
  rw [← mul_assoc (r:ℝ) (S.card:ℝ),← ht.card_real]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left hb.price (Nat.cast_nonneg T.card))

lemma Budget.upgrade (hb : Budget b m a p q K) (ha : Anchor G j x K A B)
    (hB : B ⊆ E) (hd : Disjoint E T) (hs : S ⊆ sites G j x) (hS : Spaced b S)
    (hr : r ≤ 8) (ht : Pack G S r T) (h : Rare G (sites G j x) p (E ∪ T)) :
    avg G.weight (avoid E T) ≤ p^T.card :=
  G.uniform.rare G.unit G.fixed hd hb.ppos.le (hb.mean_return ha
    (hB.trans Finset.subset_union_left) Finset.subset_union_right hs hS hr ht h)

end Bulk.Net
