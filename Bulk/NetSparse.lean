module

public import Bulk.NetBounded

/-! # Controlling a sparse average by the common value at the top -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


variable {φ : V → ℝ} {K : ℕ}

def focus (G : Network ι V b m) (R : Finset ι) (j : ℕ) (x : Point) (φ : V → ℝ) :=
  clamp (Block.field b (tree G R) (φ ∘ G.root) j x)

lemma Budget.sparse_climb (hb : Budget b m a p q K)
    (hs : S ⊆ sites G j x) (hS : Spaced b S)
    (he : variation G.tail G.ref R φ ≤ 72 * S.card) :
    climb b (tree G R) (φ ∘ G.root) (flag S) j x ≤ S.card * q := by
  have hw : total b (flag S) j x = S.card := by
    rw [total,sum_flag,Finset.inter_eq_right.mpr (hs.trans (leaves_in _ _ _ _))]
  have h1 := (tree_thick G R).trace hb.wide (usage_nn G R φ) (usage_local G R φ)
    (flag_nn S) zero_le_one (hS.sparse hb.growth j) x
  rw [hw,mul_one] at h1
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr G.pos
  have h2 := (usage_total G R φ j x).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have h3 := h1.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h2 hb.wide.fee_pos.le) (by positivity))
  have hf : 16 * (S.card:ℝ) * (fee b a * (4/m * (72*S.card))) ≤ ((S.card:ℝ) * q)^2 := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hb.enough (sq_nonneg (S.card:ℝ))]
  exact le_of_sq_le_sq (h3.trans hf) (mul_nonneg (Nat.cast_nonneg _) hb.qpos.le)

lemma Budget.sparse_mean (hb : Budget b m a p q K)
    (hs : S ⊆ sites G j x) (hS : Spaced b S)
    (he : variation G.tail G.ref R φ ≤ 72 * S.card)
    (hf : ∀ v, 0 ≤ φ v ∧ φ v ≤ 1) :
    |(∑ z ∈ S, φ (G.root z)) - S.card * focus G R j x φ| ≤
      S.card*q + miss G j x S R := by
  let c := Block.field b (tree G R) (φ ∘ G.root) j x
  have hh : ∀ z ∈ S, |φ (G.root z) - clamp c| ≤
      (if z ∈ retained G R j x then |φ (G.root z) - c| else 0) +
      mark (z ∉ retained G R j x) := by
    intro z _
    have h1 := hf (G.root z)
    by_cases hz : z ∈ retained G R j x
    · rw [ite_eq_left hz,mark_false (not_not.mpr hz),add_zero]
      have h := clamp_sq (φ (G.root z)) c
      rw [clamp_id h1.1 h1.2] at h
      exact le_of_sq_le_sq (by rwa [sq_abs,sq_abs]) (abs_nonneg _)
    · rw [ite_eq_right hz,mark_true hz,zero_add,abs_le]
      constructor <;> linarith [(clamp_mem c).1,(clamp_mem c).2,h1.1,h1.2]
  have h1 := Finset.sum_le_sum hh
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter] at h1
  have h2 := hb.sparse_climb hs hS he
  simp only [climb,flag,ite_mul,one_mul,zero_mul,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Function.comp_apply] at h2
  rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (h1.trans (add_le_add ?_ le_rfl))
  rw [Finset.inter_comm]
  exact h2

end Bulk.Net
