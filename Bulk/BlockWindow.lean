module

public import Bulk.BlockTrace

/-! # Local averages compared with a single center at the top of the tree -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



open Classical

variable {b j k : ℕ} {M : Mask} {x : Point} {a : ℝ} {f D : Point → ℝ}

def vol (b j : ℕ) : ℝ := ((b:ℝ)^3)^j

@[simp] lemma size_zero (b : ℕ) : vol b 0 = 1 := by simp [vol]

lemma size_pos (hb : 0 < b) (j : ℕ) : 0 < vol b j := by unfold vol; positivity

lemma size_add (b j k : ℕ) : vol b (j+k) = vol b j * vol b k := pow_add _ _ _

lemma cast_size (b j : ℕ) (x : Point) : ((descend b j x).card:ℝ) = vol b j := by
  simp [vol]

def flag (A : Finset Point) (z : Point) : ℝ := if z ∈ A then 1 else 0

lemma flag_nn (A : Finset Point) (z : Point) : 0 ≤ flag A z := by unfold flag; split <;> norm_num

lemma sum_flag (A B : Finset Point) : ∑ z ∈ A, flag B z = ((A ∩ B).card:ℝ) := by
  simp [flag]

lemma flag_total (b j k : ℕ) (x y : Point) :
    total b (flag (descend b k y)) j x ≤ min (vol b j) (vol b k) := by
  rw [total,sum_flag,← cast_size b j x,← cast_size b k y]
  exact le_min (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left))
    (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))

lemma Wide.volume (hb : Wide b a) : a ≤ (b:ℝ)^3 := by
  have h : (1:ℝ) ≤ b := by have := hb.width;have := hb.growth;linarith
  exact le_trans (by linarith [hb.growth,hb.width] : a ≤ b)
    (le_self_pow₀ h (by decide))

lemma Wide.sparse_box (hb : Wide b a) (j k : ℕ) (y : Point) :
    Sparse b a (vol b k / a^k) j (flag (descend b k y)) := by
  intro i _ z
  refine (flag_total b i k z y).trans ?_
  have ha := hb.pos
  rcases le_total i k with e|e
  · refine (min_le_left _ _).trans ?_
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [size_add,pow_add]
    have h : a^l ≤ vol b l := pow_le_pow_left₀ ha.le hb.volume l
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    rw [mul_comm (a^i),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by unfold vol; positivity)) (by positivity)
  · refine (min_le_right _ _).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.growth e) (by unfold vol; positivity)

theorem Thick.window (ht : Thick b M) (hb : Wide b a) (hn : ∀ z, 0 ≤ D z)
    (hl : Local (M 0) f D) (j k : ℕ) (x y : Point) :
    (∑ z ∈ leaves b M j x ∩ descend b k y, |f z - field b M f j x|)^2 ≤
      16 * vol b k * (fee b a * (vol b k / a^k) * total b D j x) := by
  have ha := hb.pos
  have hp : 0 ≤ vol b k / a^k := by unfold vol; positivity
  have he := ht.trace hb hn hl (flag_nn (descend b k y)) hp (hb.sparse_box j k y) x
  simp only [climb,flag,ite_mul,one_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((flag_total b j k x y).trans (min_le_right _ _)) (by norm_num))
    (mul_nonneg (mul_nonneg hb.fee_pos.le hp) (total_nn hn _ _ _)))

end Bulk.Block
