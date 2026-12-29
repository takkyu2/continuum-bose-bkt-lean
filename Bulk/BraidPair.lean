module

public import Bulk.BraidOne

/-! # A diagonal cost of one per sampled particle and a quadratic off-diagonal bound -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route.Table
open Bulk.Wire Bulk.Prune Bulk.Block Classical MeasureTheory
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j M : ℕ}
  {D : Table ι} {g : D.Gas} {π : Perm ι} {r ε p η K B : ℝ} {d : Way} {i k : ι} {S U : Finset ι}


def collisions (π : Perm ι) (S : Finset ι) := ∑ i ∈ S, ∑ k ∈ S, hit π i k

omit [Fintype ι] [DecidableEq ι] in
lemma collisions_nn (π : Perm ι) (S : Finset ι) : 0 ≤ collisions π S :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hit_mem _ _ _).1

omit [DecidableEq ι] in
lemma Fine.fee_le (h : Fine g r η) (t : State ι) (d : Way) (i : ι) :
    Braid.fee (D.paid η) d t i ≤ 1 := by
  unfold Braid.fee
  split
  · exact h.pay.le _ _
  · exact zero_le_one

lemma Fine.diagonal (h : Fine g r η) (hb : D.back π ≠ 0) (i : ι) (d : Way) :
    avg (g.rateLaw r π) (fun c => Braid.fee (D.paid η) d (π,c) i *
      Braid.fee (D.paid η) d (π,c) i) ≤ g.part π .univ := by
  have hs : ∑ c, g.rateLaw r π c = g.part π .univ := marks_sum _ (h.unit π)
  rw [← hs]
  exact Finset.sum_le_sum fun c _ => mul_le_of_le_one_right (h.law_nn hb c)
    ((mul_le_of_le_one_left (h.pay.fee_nn _ _ _) (h.fee_le _ _ _)).trans (h.fee_le _ _ _))

lemma Fine.term (h : Fine g r η) (hb : D.back π ≠ 0) (i k : ι) (d : Way) :
    avg (g.rateLaw r π) (fun c => Braid.fee (D.paid η) d (π,c) i *
      (Braid.fee (D.paid η) d (π,c) k * hit π i k)) ≤
        g.part π .univ * ((if k = i then 1 else 0) + r^2 * hit π i k) := by
  simp only [← mul_assoc,avg_right]
  by_cases he : k = i
  · subst k
    rw [hit_self,ite_eq_left rfl,mul_one,mul_one]
    exact (h.diagonal hb i d).trans (le_mul_of_one_le_right ((g.lawAt π).nn _ _)
      (le_add_of_nonneg_right (sq_nonneg _)))
  rw [ite_eq_right he,zero_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.upper_pair hb (Ne.symm he) d) (hit_mem _ _ _).1

lemma Fine.subtotal (h : Fine g r η) (hb : D.back π ≠ 0) (S : Finset ι) (d : Way) :
    avg (g.rateLaw r π) (fun c => ∑ i ∈ S, ∑ k ∈ S, Braid.fee (D.paid η) d (π,c) i *
      (Braid.fee (D.paid η) d (π,c) k * hit π i k)) ≤
        g.part π .univ * (S.card + r^2 * collisions π S) := by
  let F := fun i k c => Braid.fee (D.paid η) d (π,c) i *
      (Braid.fee (D.paid η) d (π,c) k * hit π i k)
  rw [avg_sum _ S (fun i c => ∑ k ∈ S, F i k c)]
  simp_rw [avg_sum _ S (F _)]
  refine (Finset.sum_le_sum fun i (_ : i ∈ S) => Finset.sum_le_sum fun k (_ : k ∈ S) =>
    h.term hb i k d).trans ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_ite_eq']
  simp [collisions]

end Bulk.Route.Table
