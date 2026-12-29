module

public import Bulk.BlockMean

/-! # Summing along an intact coordinate line -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



variable {b : ℕ} {f D : Fin b → ℝ}

private lemma le_line (hD : ∀ i, 0 ≤ D i)
    (h : ∀ i j : Fin b, i.val + 1 = j.val → (f i - f j)^2 ≤ D i + D j)
    {r s : Fin b} (hrs : r.val ≤ s.val) : (f s - f r)^2 ≤ 2 * b * ∑ i, D i := by
  let F (x : ℕ) := if h : x < b then f ⟨x,h⟩ else 0
  let U (x : ℕ) := if h : x < b then D ⟨x,h⟩ else 0
  have hu (x) : 0 ≤ U x := by unfold U; split <;> simp [hD]
  have hp : ∑ i, D i = ∑ x ∈ Finset.range b, U x := Finset.sum_fin_eq_sum_range _
  have he : ∑ x ∈ Finset.Ico r.val s.val, (F (x+1) - F x) = f s - f r := by
    rw [Finset.sum_Ico_sub _ hrs]; simp [F]
  have hf : ∑ x ∈ Finset.Ico r.val s.val, (F (x+1)-F x)^2 ≤
      ∑ x ∈ Finset.Ico r.val s.val, (U x + U (x+1)) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have h1 := (Finset.mem_Ico.mp hx).2
    have ht : x+1 < b := by omega
    have ht' : x < b := by omega
    simp only [F,U,dite_eq_left ht,dite_eq_left ht']
    rw [sq_sub_comm]
    exact h _ _ rfl
  have he1 : ∑ x ∈ Finset.Ico r.val s.val, U x ≤ ∑ i, D i := by
    rw [hp]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hx =>
      Finset.mem_range.mpr ((Finset.mem_Ico.mp hx).2.trans s.isLt)) (fun _ _ _ => hu _)
  have he2 : ∑ x ∈ Finset.Ico r.val s.val, U (x+1) ≤ ∑ i, D i := by
    simp_rw [add_comm _ (1:ℕ)]
    rw [Finset.sum_Ico_add,hp]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hx =>
      Finset.mem_range.mpr ((Finset.mem_Ico.mp hx).2.trans_le s.isLt)) (fun _ _ _ => hu _)
  rw [Finset.sum_add_distrib] at hf
  rw [← he]
  refine (sum_sq _ _).trans ?_
  rw [Nat.card_Ico,show (2:ℝ)*b*∑ i, D i = b * ((∑ i, D i) + ∑ i, D i) by ring]
  exact mul_le_mul (by exact_mod_cast (show s.val - r.val ≤ b by omega))
    (hf.trans (add_le_add he1 he2)) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

lemma line (hD : ∀ i, 0 ≤ D i)
    (h : ∀ i j : Fin b, i.val + 1 = j.val → (f i - f j)^2 ≤ D i + D j)
    (r s : Fin b) : (f s - f r)^2 ≤ 2 * b * ∑ i, D i := by
  rcases le_total r.val s.val with e|e
  · exact le_line hD h e
  · rw [sq_sub_comm]
    exact le_line hD h e

end Bulk.Block
