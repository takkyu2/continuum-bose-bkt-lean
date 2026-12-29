module

public import Bulk.NetPopulation

/-! # Comparing an observable on any window with a common potential -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


variable {ε : ℝ} {φ : V → ℝ} {g : ι → ℝ}

/-- The observation window is large compared with the number of pins. -/
def Scale (b m : ℕ) (a : ℝ) (n k : ℕ) (ε : ℝ) :=
  256 * fee b a * n ≤ m * a^k * ε^2

lemma Scale.mono {n : ℕ} (hs : Scale b m a n k ε) (hb : Wide b a) (h : k ≤ j) :
    Scale b m a n j ε :=
  le_trans hs (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.growth h) (Nat.cast_nonneg _)) (sq_nonneg _))

lemma variation_mean (hb : Wide b a) (he : 0 ≤ ε) (hs : Scale b m a P.card k ε)
    (hv : variation G.tail G.ref R φ ≤ 4 * P.card) (j : ℕ) (x y : Point) :
    (∑ z ∈ room G R j x k y, |φ (G.root z) - Block.field b (tree G R) (φ ∘ G.root) j x|) ≤
      ε * vol b k := by
  have ha := hb.pos
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr G.pos
  have hb0 : 0 < b := by have := hb.size;omega
  have hk := size_pos hb0 k
  have h1 := (tree_thick G R).window hb (usage_nn G R φ) (usage_local G R φ) j k x y
  have h2 := (usage_total G R φ j x).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))
  have h3 := h1.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h2 (mul_nonneg hb.fee_pos.le (by positivity))) (by positivity))
  refine le_of_sq_le_sq (h3.trans ?_) (by positivity)
  field_simp
  unfold Scale at hs
  linarith only [hs]

lemma Scale.count {n : ℕ} (hs : Scale b m a n k ε) (hb : Wide b a) :
    (n:ℝ) ≤ cap b m k * ε^2 := by
  have h1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by have := hb.size;omega)
  have hf : 1 ≤ 256 * fee b a := by
    unfold fee
    nlinarith [hb.growth,one_le_mul_of_one_le_of_one_le h1 hb.growth]
  have hl : a^k ≤ vol b k := pow_le_pow_left₀ hb.pos.le hb.volume _
  refine (le_mul_of_one_le_left (Nat.cast_nonneg _) hf).trans (le_trans hs ?_)
  unfold cap
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith : (m:ℝ) ≤ 32*m) hl (pow_nonneg hb.pos.le _) (by positivity))
    (sq_nonneg _)

lemma discrepancy_mean (hb : Wide b a) (he : 0 ≤ ε) (hs : Scale b m a P.card k ε)
    (hd : discrepancy G.tail R g φ ≤ P.card) (j : ℕ) (x y : Point) :
    |(∑ i ∈ pane G R j x k y, g i) - (∑ i ∈ pane G R j x k y, φ (G.tail i))| ≤
      ε * cap b m k := by
  have hc := (G.cap (by have := hb.size;omega) k).le
  have hh : pane G R j x k y ⊆ R := Finset.inter_subset_right
  rw [← Finset.sum_sub_distrib]
  refine le_of_sq_le_sq ?_ (mul_nonneg he hc)
  rw [sq_abs]
  have h2 := hd.trans (hs.count hb)
  have h3 := (Finset.sum_le_sum_of_subset_of_nonneg hh
    (fun _ _ _ => sq_nonneg _)).trans h2
  exact (sum_sq _ _).trans ((mul_le_mul (pane_card G R _ _ _ _) h3
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) hc).trans (le_of_eq (by ring)))

end Bulk.Net
