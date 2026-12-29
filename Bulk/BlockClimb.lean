module

public import Bulk.BlockRate

/-! # A trace inequality for arbitrary nonnegative weights on the surviving sites -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



open Classical

variable {b j : ℕ} {M : Mask} {x y : Point} {a K : ℝ} {f D w : Point → ℝ}

def Sparse (b : ℕ) (a K : ℝ) (j : ℕ) (w : Point → ℝ) :=
  ∀ k ≤ j, ∀ y, total b w k y ≤ K * a^k

def spend (b : ℕ) (a K t : ℝ) (j : ℕ) (x : Point) (w D : Point → ℝ) :=
  t^2 * total b w j x + fee b a * K * total b D j x

lemma spend_nn (hb : Wide b a) (hw : ∀ y, 0 ≤ w y) (hd : ∀ y, 0 ≤ D y)
    (hk : 0 ≤ K) (t : ℝ) (j : ℕ) (x : Point) : 0 ≤ spend b a K t j x w D :=
  add_nonneg (mul_nonneg (sq_nonneg _) (total_nn hw _ _ _))
    (mul_nonneg (mul_nonneg hb.fee_pos.le hk) (total_nn hd _ _ _))

lemma sum_spend (b : ℕ) (a K t : ℝ) (j : ℕ) (x : Point) (w D : Point → ℝ) :
    ∑ y ∈ Node b x, spend b a K t j y w D = spend b a K t (j+1) x w D := by
  simp only [spend,Finset.sum_add_distrib,← Finset.mul_sum,total]
  rw [sum_node b j x w,sum_node b j x D]

lemma leaf_weight (hw : ∀ y, 0 ≤ w y) (b : ℕ) (M : Mask) (j : ℕ) (x : Point) :
    ∑ z ∈ leaves b M j x, w z ≤ total b w j x :=
  Finset.sum_le_sum_of_subset_of_nonneg (leaves_in _ _ _ _) (fun i _ _ => hw i)

def climb (b : ℕ) (M : Mask) (f w : Point → ℝ) (j : ℕ) (x : Point) :=
  ∑ z ∈ leaves b M j x, w z * |f z - field b M f j x|

lemma climb_nn (hw : ∀ y, 0 ≤ w y) (b : ℕ) (M : Mask) (f : Point → ℝ) (j : ℕ) (x : Point) :
    0 ≤ climb b M f w j x := Finset.sum_nonneg fun _ _ => mul_nonneg (hw _) (abs_nonneg _)

lemma climb_step (ht : Thick b M) (hb : Wide b a) (hn : ∀ z, 0 ≤ D z)
    (hl : Local (M 0) f D) (hw : ∀ z, 0 ≤ w z) (hk : 0 ≤ K)
    (hc : Sparse b a K (j+1) w) {t : ℝ} (ht' : 0 ≤ t) (hx : M (j+1) x) :
    t * climb b M f w (j+1) x ≤
      (∑ y ∈ Node b x, t * climb b M f w j y) +
      (1/2:ℝ)^j * spend b a K t (j+1) x w D := by
  let c := field b M f (j+1) x

  let e := total b D (j+1) x
  let Z := 18*b * rate a ^ j * e
  have he : 0 ≤ e := total_nn hn _ _ _
  have hz : 0 ≤ Z := mul_nonneg (mul_nonneg (by positivity)
    (pow_nonneg hb.rate_pos.le _)) he
  have h1 (y : Point) (hy : y ∈ Node b x) :
      t * ∑ z ∈ leaves b M j y, w z * |f z - c| ≤
        t * climb b M f w j y + t * (total b w j y * |√Z|) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (leaf_weight hw b M j y) (abs_nonneg _)))) ht'
    unfold climb
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z hzz => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans
      (add_le_add le_rfl ?_)) (hw z)
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact ht.next hb hn hl hx hy (leaves_mem hzz))
  have h2 := Finset.sum_le_sum h1
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at h2
  have heq : ∑ y ∈ Node b x, t * (total b w j y * |√Z|) =
      t * ((∑ y ∈ Node b x, total b w j y) * |√Z|) := by rw [← Finset.mul_sum,← Finset.sum_mul]
  rw [heq] at h2
  have h3 : ∑ y ∈ Node b x, total b w j y = total b w (j+1) x := (sum_node b j x w).symm
  rw [h3] at h2
  rw [climb,leaf_sum b hx]
  refine h2.trans (add_le_add le_rfl ?_)
  exact spread_scalar hb (total_nn hw _ _ _) hk he (hc _ le_rfl x) (Real.sq_sqrt hz).le

end Bulk.Block
