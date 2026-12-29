module

public import Bulk.BlockLeaves

/-! # One step of coarse graining for a field with local costs -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



variable {b j : ℕ} {M : Mask} {x y : Point} {q : ℝ}
  {f D : Point → ℝ}

def field (b : ℕ) (M : Mask) (f : Point → ℝ) : ℕ → Point → ℝ
  | 0 => f
  | j+1 => fun x => center (row b M j x) (fun i => field b M f j (child x i))

def total (b : ℕ) (D : Point → ℝ) (j : ℕ) (x : Point) :=
  ∑ z ∈ descend b j x, D z

def Local (A : Point → Prop) (f D : Point → ℝ) : Prop :=
  ∀ x d, A x → A (x+step d) → (f x - f (x+step d))^2 ≤ D x + D (x+step d)

lemma Local.block (h : Local (M j) f D) (b : ℕ) (x : Point) :
    Regular (row b M j x) (fun i => f (child x i)) (fun i => D (child x i)) := by
  intro d r s t u hrs hr hs
  rw [mem_row] at hr hs
  dsimp only
  rw [← axis_add x d hrs] at hs ⊢
  exact h _ _ hr hs

lemma Local.join (h : Local (M j) f D) (x : Point) (d : Axis) {r s : Fin b}
    (hr : r.val + 1 = b) (hs : s.val = 0) :
    Join (row b M j x) (row b M j (x+step d))
      (fun i => f (child x i)) (fun i => f (child (x+step d) i))
      (fun i => D (child x i)) (fun i => D (child (x+step d) i)) d r s := by
  intro t u h1 h2
  rw [mem_row] at h1 h2
  dsimp only
  rw [← child_cross x d hr hs] at h2 ⊢
  exact h _ _ h1 h2

lemma total_nn (hn : ∀ k, 0 ≤ D k) (b j : ℕ) (x : Point) : 0 ≤ total b D j x :=
  Finset.sum_nonneg fun _ _ => hn _

@[simp] lemma total_zero (b : ℕ) (D : Point → ℝ) (x : Point) : total b D 0 x = D x := by
  simp [total]

@[simp] lemma field_zero (b : ℕ) (M : Mask) (f : Point → ℝ) : field b M f 0 = f := rfl

lemma total_succ (b : ℕ) (D : Point → ℝ) (j : ℕ) (x : Point) :
    total b D (j+1) x = ∑ i : Cell b, total b D j (child x i) := by
  rw [total,sum_node,node_sum]; rfl

lemma total_sub {k : ℕ} (hn : ∀ z, 0 ≤ D z) (hy : y ∈ descend b j x) :
    total b D k y ≤ total b D (j+k) x :=
  Finset.sum_le_sum_of_subset_of_nonneg (descend_in hy k) fun _ _ _ => hn _

lemma total_child (hn : ∀ z, 0 ≤ D z) (hy : y ∈ Node b x) :
    total b D j y ≤ total b D (j+1) x :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun _ hz => node_trans hy hz) fun _ _ _ => hn _

theorem Thick.coarse (ht : Thick b M) (hb : 24 ≤ b) (hq : 240 ≤ b*q)
    (hn : ∀ z, 0 ≤ D z) (h : Local (M 0) f D) (j : ℕ) :
    Local (M j) (field b M f j) (fun x => q^j * total b D j x) := by
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hq' : 0 < q := pos_of_mul_pos_right (by linarith : 0 < (b:ℝ)*q) hb'.le
  induction j with
  | zero => simpa using h
  | succ j ih =>
    intro x d h1 h2
    let r : Fin b := ⟨b-1,by omega⟩
    let s : Fin b := ⟨0,by omega⟩
    have H := between (ht _ _ h1) (ht _ _ h2) hb
      (fun i => mul_nonneg (pow_nonneg hq'.le _) (total_nn hn _ _ _))
      (fun i => mul_nonneg (pow_nonneg hq'.le _) (total_nn hn _ _ _))
      (ih.block b x) (ih.block b (x+step d))
      (ih.join x d (r := r) (s := s) (by simp [r];omega) rfl)
    rw [← Finset.mul_sum,← Finset.mul_sum,← total_succ,← total_succ] at H
    refine (mul_le_mul_iff_right₀ hb').mp (le_trans H ?_)
    refine le_trans (mul_le_mul_of_nonneg_right hq
      (add_nonneg (mul_nonneg (pow_nonneg hq'.le _) (total_nn hn _ _ _))
        (mul_nonneg (pow_nonneg hq'.le _) (total_nn hn _ _ _)))) ?_
    rw [pow_succ]; exact le_of_eq (by ring)

end Bulk.Block
