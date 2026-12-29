module

public import Bulk.PillarReach

/-! # Charge a failed tile to losses in its three columns -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pillars

open Finset Classical Bulk.Block
variable {K R M b j : ℕ} {d : Axis} {t u i : Fin K}
  {I : Set Point} {U : Finset Point} {A : Point → Prop} {f D : Point → ℝ}

def side {α : Type} (d : Axis) (p : Tri α) : α × α :=
  match d with
  | .x => (p.2.1,p.2.2)
  | .y => (p.2.2,p.1)
  | .z => (p.1,p.2.1)

def cost (R M : ℕ) (A : Point → Prop) (p : Cell K) :=
  M * load R (loss A) p + ∑ d : Axis, column R (loss A) d (side d p).1 (side d p).2

def Usable (R M : ℕ) (A : Point → Prop) (p : Cell K) :=
  Clean R A p ∧ ∀ d : Axis, column R (loss A) d (side d p).1 (side d p).2 ≤ (M:ℝ)

lemma column_nn (R : ℕ) (A : Point → Prop) (d : Axis) (t u : Fin K) :
    0 ≤ column R (loss A) d t u := sum_nonneg fun _ _ => load_nn (loss_nn A) _ _

lemma cost_nn (p : Cell K) : 0 ≤ cost R M A p := add_nonneg
  (mul_nonneg (by positivity) (load_nn (loss_nn A) _ _)) (sum_nonneg fun _ _ => column_nn _ _ _ _ _)

lemma usable {p : Cell K} (h : cost R M A p < (M:ℝ)) : Usable R M A p := by
  have hc : ∀ d : Axis, 0 ≤ column R (loss A) d (side d p).1 (side d p).2 :=
    fun d => column_nn _ _ _ _ _
  unfold cost at h
  constructor
  · by_contra he
    exact h.not_ge ((le_mul_of_one_le_right (by positivity) (dirty he)).trans
      (le_add_of_nonneg_right (sum_nonneg fun d _ => hc d)))
  · intro d
    exact (single_le_sum (fun d _ => hc d) (mem_univ d)).trans
      ((le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg M)
        (load_nn (loss_nn A) R p))).trans h.le)

lemma column_sum (R : ℕ) (D : Point → ℝ) (d : Axis) :
    ∑ p : Cell K, column R D d (side d p).1 (side d p).2 = K * ∑ x ∈ grid K R, D x := by
  rw [sum_tiles]
  change _ = (K:ℝ) * ∑ p : Cell K, load R D p
  rw [← line_sum d,← line_sum d (load R D)]
  have h (r t u : Fin K) : side d (atLine d r t u) = (t,u) := by cases d <;> rfl
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [column,load,Finset.mul_sum]

lemma cost_sum (hM : M ≤ K) : ∑ p : Cell K, cost R M A p ≤
    4 * K * ∑ x ∈ grid K R, loss A x := by
  unfold cost
  rw [sum_add_distrib,← mul_sum,sum_comm (f:=fun p d =>
    column R (loss A) d (side d p).1 (side d p).2)]
  simp_rw [column_sum]
  rw [sum_const,card_univ,show Fintype.card Axis = 3 by decide,nsmul_eq_mul]
  have he : ∑ p : Cell K, load R (loss A) p = ∑ x ∈ grid K R, loss A x := by
    rw [sum_tiles];rfl
  rw [he]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hM)
    (show 0 ≤ ∑ x ∈ grid K R, loss A x from sum_nonneg fun _ _ => loss_nn _ _)]

end Bulk.Pillars
