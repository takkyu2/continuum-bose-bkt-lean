module

public import Bulk.PillarControl

/-! # A single anchor controls the returns from every box in the family -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net

open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T B : Finset ι} {x y : Point} {j k l K F r : ℕ}
    {S A C : Finset Point} {p q a w : ℝ} {φ : V → ℝ}

lemma Guard.pinned (hg : Guard b m K j l F a p q w) (hc : Hub G j l C w)
    (hx : x ∈ C) (hy : y ∈ C) (ha : Anchor G j x K A B)
    (hB : B ⊆ P) {r : ℕ} (hs : S ⊆ sites G j y) (hS : Spaced b S)
    (hr : r ≤ 8) (ht : Pack G S r T)
    (he : variation G.tail G.ref R φ + (∑ i ∈ P, φ (G.tail i)^2) ≤ 9 * T.card)
    (hf : ∀ v, 0 ≤ φ v ∧ φ v ≤ 1) :
    ∑ i ∈ T, φ (G.tail i) ≤
      T.card * (4*q + outage G j C R + miss G j x A R / A.card) + r * miss G j y S R := by
  have hS' : (S.card:ℝ) ≤ A.card := by
    have he' := hS j y
    rw [Finset.inter_eq_left.mpr (hs.trans (leaves_in _ _ _ _))] at he'
    rw [ha.sample.2.2.1]
    exact_mod_cast he'
  have h1 : 9 * (T.card:ℝ) ≤ 72 * S.card := by
    have hr' : (r:ℝ) ≤ 8 := by exact_mod_cast hr
    rw [ht.card_real]
    nlinarith [mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg S.card : (0:ℝ) ≤ _)]
  have h2 := hg.budget.bound_focus ha hB (he.trans (by linarith)) hf
  have h3 : 0 ≤ (∑ i ∈ P, φ (G.tail i)^2) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 := (abs_le.mp (hg.budget.sparse_mean hs hS (by linarith) hf)).2
  have hu : (A.card:ℝ) ≤ F := by rw [ha.sample.2.2.1];exact_mod_cast hg.big
  have hv := hg.focus_shift hc hx hy (show variation G.tail G.ref R φ ≤ 72 * F by linarith)
  rw [ht φ,ht.card_real]
  have h5 : (∑ z ∈ S, φ (G.root z)) ≤ S.card * (4*q + outage G j C R + miss G j x A R / A.card) +
      miss G j y S R := by
    linarith [mul_le_mul_of_nonneg_left (hv.trans (add_le_add h2 le_rfl)) (Nat.cast_nonneg S.card : (0:ℝ) ≤ _)]
  exact (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg r)).trans
    (le_of_eq (by ring))

lemma Guard.response (hg : Guard b m K j l F a p q w) (hc : Hub G j l C w)
    (hx : x ∈ C) (hy : y ∈ C) (ha : Anchor G j x K A B)
    (hB : B ⊆ P) (htp : T ⊆ P) (hs : S ⊆ sites G j y) (hS : Spaced b S)
    (hr : r ≤ 8) (ht : Pack G S r T) (hm : 0 < mass G.weight P R) :
    avg (slice G.weight P R) (returned P T) ≤
      T.card * (4*q + outage G j C R + miss G j x A R / A.card) + r * miss G j y S R := by
  obtain ⟨φ,hf,he,hφ⟩ := bounded_return G hm htp
  obtain ⟨π,_,hπ⟩ := slice_witness hm
  have htr := htp.trans (active_eq_iff.mp hπ).1
  refine le_trans (le_of_eq ?_) (hg.pinned hc hx hy ha hB hs hS hr ht he hf)
  unfold returned
  rw [avg_sum _ T (fun i π => ink π P T i)]
  exact Finset.sum_congr rfl fun i hi => (hφ i (htr hi)).symm

lemma Guard.mean_return (hg : Guard b m K j l F a p q w) (hc : Hub G j l C w)
    (hx : x ∈ C) (hy : y ∈ C) (ha : Anchor G j x K A B)
    (hB : B ⊆ P) (htp : T ⊆ P) (hs : S ⊆ sites G j y) (hS : Spaced b S)
    (hr : r ≤ 8) (ht : Pack G S r T) (h : reserveAll G j C p P) :
    avg G.weight (returned P T) ≤ T.card * p^4 := by
  refine le_trans (slice_compare G.unit P (fun _ => returned P T)
    (fun R => T.card * (4*q + outage G j C R + miss G j x A R / A.card) + r * miss G j y S R)
    (fun _ hm => hg.response hc hx hy ha hB htp hs hS hr ht hm)) ?_
  simp only [div_eq_mul_inv]
  rw [avg_add,avg_left,avg_left,avg_add,avg_add,G.unit.const,avg_right,← div_eq_mul_inv]
  have hA : (0:ℝ) < A.card := by rw [ha.sample.2.2.1]; positivity
  have h1 : avg G.weight (fun π => miss G j x A (active π P)) / A.card ≤ 2*q :=
    (div_le_iff₀ hA).mpr (((h x hx).expect_miss hg.budget ha.on).trans (le_of_eq (mul_comm _ _)))
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (hg.reliable hc h)) h1)
    (Nat.cast_nonneg T.card)) (mul_le_mul_of_nonneg_left ((h y hy).expect_miss hg.budget hs)
    (Nat.cast_nonneg r))) ?_
  rw [← mul_assoc (r:ℝ) (S.card:ℝ),← ht.card_real]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left hg.price (Nat.cast_nonneg T.card))

lemma Guard.upgrade (hg : Guard b m K j l F a p q w) (hc : Hub G j l C w)
    (hx : x ∈ C) (hy : y ∈ C) (ha : Anchor G j x K A B)
    (hB : B ⊆ E) (hd : Disjoint E T) (hs : S ⊆ sites G j y) (hS : Spaced b S)
    (hr : r ≤ 8) (ht : Pack G S r T) (h : reserveAll G j C p (E ∪ T)) :
    avg G.weight (avoid E T) ≤ p^T.card :=
  G.uniform.rare G.unit G.fixed hd hg.budget.ppos.le (hg.mean_return hc hx hy ha
    (hB.trans Finset.subset_union_left) Finset.subset_union_right hs hS hr ht h)

end Bulk.Net
