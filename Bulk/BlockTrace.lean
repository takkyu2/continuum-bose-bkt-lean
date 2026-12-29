module

public import Bulk.BlockClimb

/-! # Volume-independent trace inequality for sparse sets -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



variable {b j : ℕ} {M : Mask} {x : Point} {a K : ℝ} {f D w : Point → ℝ}

lemma Thick.weighted_steps (ht : Thick b M) (hb : Wide b a) (hn : ∀ z, 0 ≤ D z)
    (hl : Local (M 0) f D) (hw : ∀ z, 0 ≤ w z) (hk : 0 ≤ K)
    (hc : Sparse b a K j w) {t : ℝ} (ht' : 0 ≤ t) (x : Point) :
    t * climb b M f w j x ≤ (2 - 2 * (1/2:ℝ)^j) * spend b a K t j x w D := by
  induction j generalizing x with
  | zero =>
    by_cases hx : M 0 x <;> simp [climb,hx]
  | succ j ih =>
    by_cases hx : M (j+1) x
    · have hc' : Sparse b a K j w := fun k hk => hc k (Nat.le_succ_of_le hk)
      have h1 := Finset.sum_le_sum (s := Node b x) (fun y _ => ih hc' y)
      conv_rhs at h1 => rw [← Finset.mul_sum,sum_spend]
      refine (climb_step ht hb hn hl hw hk hc ht' hx).trans ?_
      exact le_trans (add_le_add h1 le_rfl) (le_of_eq (by rw [pow_succ];ring))
    · have h1 : (1/2:ℝ)^(j+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      simp only [climb,leaves_off b hx,Finset.sum_empty,mul_zero]
      exact mul_nonneg (by linarith) (spend_nn hb hw hn hk _ _ _)

theorem Thick.weighted (ht : Thick b M) (hb : Wide b a) (hn : ∀ z, 0 ≤ D z)
    (hl : Local (M 0) f D) (hw : ∀ z, 0 ≤ w z) (hk : 0 ≤ K)
    (hc : Sparse b a K j w) {t : ℝ} (ht' : 0 ≤ t) (x : Point) :
    t * climb b M f w j x ≤ 2 * (t^2 * total b w j x + fee b a * K * total b D j x) :=
  (ht.weighted_steps hb hn hl hw hk hc ht' x).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (spend_nn hb hw hn hk t j x))

theorem Thick.trace (ht : Thick b M) (hb : Wide b a) (hn : ∀ z, 0 ≤ D z)
    (hl : Local (M 0) f D) (hw : ∀ z, 0 ≤ w z) (hk : 0 ≤ K)
    (hc : Sparse b a K j w) (x : Point) :
    (climb b M f w j x)^2 ≤ 16 * total b w j x * (fee b a * K * total b D j x) := by
  let c := climb b M f w j x
  let W := total b w j x
  have hw' : 0 ≤ W := total_nn hw _ _ _
  rcases hw'.eq_or_lt with he|he
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hw z)).mp he.symm
    have h1 : c = 0 := Finset.sum_eq_zero fun z h => by
      rw [hz z (leaves_in b M j x h),zero_mul]
    change c^2 ≤ 16 * W * _
    rw [← he,h1];simp
  · have hh := ht.weighted hb hn hl hw hk hc
      (div_nonneg (climb_nn hw b M f j x) (by positivity : 0 ≤ 4*W)) x
    change c / (4*W) * c ≤ 2*((c/(4*W))^2 * W + _) at hh
    change c^2 ≤ 16 * W * _
    field_simp at hh
    linarith

end Bulk.Block
