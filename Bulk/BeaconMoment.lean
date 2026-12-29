module

public import Bulk.BeaconMarks
public import Bulk.BeaconObserve

/-! # The first sample recovers the unweighted, unmarked pair statistic -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn.Beacon
open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J b m k N : ℕ} {X : Par} {p q ε η D H r : ℝ}


open Wire

variable {α : ℝ} {i t : Fin n} {π : Perm (Fin n)}

lemma card_expect (h : UnitLaw (markWeight α (ι := Fin n))) :
    avg (markWeight α) (fun σ : Finset (Fin n) => (σ.card:ℝ)) = n*α := by
  have he (σ : Finset (Fin n)) : (σ.card:ℝ) = ∑ i, chosen i σ := by
    simp [chosen]
  rw [funext he,avg_sum _ _ chosen]
  simp [first h]

lemma choose_cost (h : UnitLaw (markWeight α (ι := Fin n))) (π : Perm (Fin n)) (i t : Fin n) :
    avg (markWeight α) (fun σ => chosen i σ * chosen t σ * hit π i t) ≤
      (if t = i then α else 0) + α^2 * hit π i t := by
  rw [avg_right]
  by_cases he : t = i
  · subst t
    have h₁ (σ) : chosen i σ * chosen i σ = chosen i σ := by
      unfold chosen;split <;> norm_num
    simp only [h₁,first h,hit_self,mul_one]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [two h (Ne.symm he),ite_eq_right he,zero_add]

lemma expand (π : Perm (Fin n)) (σ : Finset (Fin n)) :
    Table.collisions π σ = ∑ i, ∑ t, chosen i σ * chosen t σ * hit π i t := by
  have he (i) : (∑ t, chosen i σ * chosen t σ * hit π i t) =
      if i ∈ σ then ∑ t ∈ σ, hit π i t else 0 := by
    by_cases hi : i ∈ σ
    · simp only [chosen,ite_eq_left hi,one_mul,ite_mul,zero_mul,
        ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    · simp [chosen,hi]
  simp only [he,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Table.collisions]

lemma collision_expect (h : UnitLaw (markWeight α (ι := Fin n))) (π : Perm (Fin n)) :
    avg (markWeight α) (Table.collisions π) ≤ n*α + α^2 * Table.collisions π .univ := by
  let F := fun i t σ => chosen i σ * chosen t σ * hit π i t
  conv_lhs => rw [funext (expand π)]
  rw [avg_sum _ _ (fun i σ => ∑ t, F i t σ)]
  simp_rw [avg_sum _ _ (F _)]
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ =>
    choose_cost h π i t) ?_
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  apply le_of_eq
  rfl

def pairCost (X : Par) (π : Perm (Fin n)) :=
  n * X.α + (fraction X/8)^2 * (n * X.α + X.α^2 * Table.collisions π .univ)

lemma pair_expect (ha : 0 ≤ X.α) (ha' : X.α ≤ 1) (π : Perm (Fin n)) :
    ∑ σ, ENNReal.ofReal (markWeight X.α σ) * pairRate X σ π ≤ ENNReal.ofReal (pairCost X π) := by
  have h := marks_unit (n:=n) ha ha'
  simp only [pairRate,← ENNReal.ofReal_mul (h.nn _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ => mul_nonneg (h.nn _)
    (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (Table.collisions_nn _ _))))]
  apply ENNReal.ofReal_le_ofReal
  change avg (markWeight X.α) (fun σ => (σ.card:ℝ) + (fraction X/8)^2 * Table.collisions π σ) ≤ _
  rw [avg_add,avg_left,card_expect h]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (collision_expect h π) (sq_nonneg _))

end Bulk.Turn.Beacon
