module

public import Bulk.NetSparse

/-! # Using many permanent pins to bound the common potential -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


variable {φ : V → ℝ} {K : ℕ} {B : Finset ι}

lemma Budget.pin_mean (hb : Budget b m a p q K) (ha : Anchor G j x K A B)
    (hB : B ⊆ P) (hp : ∑ i ∈ P, φ (G.tail i)^2 ≤ 72 * A.card) :
    ∑ z ∈ A, φ (G.root z) ≤ A.card * q := by
  have h1 : ∑ i ∈ B, φ (G.tail i)^2 ≤ 72 * A.card :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => sq_nonneg _)) hp
  rw [ha.pins (fun v => φ v ^ 2)] at h1
  have h2 := mul_le_mul_of_nonneg_right hb.large (Nat.cast_nonneg A.card : (0:ℝ) ≤ _)
  have h3 : ∑ z ∈ A, φ (G.root z)^2 ≤ q^2 * A.card := by
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hb.anchor_pos : (0:ℝ) < K)).mp
    linarith
  have h4 := (sum_sq A (φ ∘ G.root)).trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
  exact le_of_sq_le_sq (h4.trans (le_of_eq (by ring))) (mul_nonneg (Nat.cast_nonneg _) hb.qpos.le)

lemma Budget.bound_focus (hb : Budget b m a p q K) (ha : Anchor G j x K A B)
    (hB : B ⊆ P)
    (he : variation G.tail G.ref R φ + (∑ i ∈ P, φ (G.tail i)^2) ≤ 72 * A.card)
    (hf : ∀ v, 0 ≤ φ v ∧ φ v ≤ 1) :
    focus G R j x φ ≤ 2*q + miss G j x A R / A.card := by
  have h1 : 0 ≤ variation G.tail G.ref R φ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i ∈ P, φ (G.tail i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 := hb.pin_mean ha hB (by linarith : ∑ i ∈ P, φ (G.tail i)^2 ≤ 72 * A.card)
  have h4 := (abs_le.mp (hb.sparse_mean ha.on ha.sample.2.1 (by linarith) hf)).1
  have hA : (0:ℝ) < A.card := by rw [ha.sample.2.2.1];positivity
  rw [← sub_le_iff_le_add',le_div_iff₀ hA]
  linarith

lemma Budget.pinned (hb : Budget b m a p q K) (ha : Anchor G j x K A B)
    (hB : B ⊆ P) {r : ℕ} (hs : S ⊆ sites G j x) (hS : Spaced b S)
    (hr : r ≤ 8) (ht : Pack G S r T)
    (he : variation G.tail G.ref R φ + (∑ i ∈ P, φ (G.tail i)^2) ≤ 9 * T.card)
    (hf : ∀ v, 0 ≤ φ v ∧ φ v ≤ 1) :
    ∑ i ∈ T, φ (G.tail i) ≤
      T.card * (3*q + miss G j x A R / A.card) + r * miss G j x S R := by
  have hS' : (S.card:ℝ) ≤ A.card := by
    have he' := hS j x
    rw [Finset.inter_eq_left.mpr (hs.trans (leaves_in _ _ _ _))] at he'
    rw [ha.sample.2.2.1]
    exact_mod_cast he'
  have h1 : 9 * (T.card:ℝ) ≤ 72 * S.card := by
    have hr' : (r:ℝ) ≤ 8 := by exact_mod_cast hr
    rw [ht.card_real]
    nlinarith [mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg S.card : (0:ℝ) ≤ _)]
  have h2 := hb.bound_focus ha hB (he.trans (by linarith)) hf
  have h3 : 0 ≤ (∑ i ∈ P, φ (G.tail i)^2) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 := (abs_le.mp (hb.sparse_mean hs hS (by linarith) hf)).2
  rw [ht φ,ht.card_real]
  have h5 : (∑ z ∈ S, φ (G.root z)) ≤ S.card * (3*q + miss G j x A R / A.card) +
      miss G j x S R := by
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg S.card : (0:ℝ) ≤ _)]
  exact (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg r)).trans
    (le_of_eq (by ring))

end Bulk.Net
