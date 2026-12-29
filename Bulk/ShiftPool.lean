module

public import Bulk.ShiftShare
public import Bulk.LayerVariance

/-! # Averaging the sum of edge data over independent planes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open Finset Classical
variable {X E : Type} [Fintype X] [Nonempty X] [AddCommMonoid E]
  {a b c : ℝ} {r : E} {g : X → E} {f : E → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I] {G : I → X → E}
  {S U : Finset I}

def pool (G : I → X → E) (S : Finset I) (f : E → ℝ) (x : E) :=
  avg fun z : I → X => f (x + ∑ j ∈ S, G j (z j))

lemma pool_ge (G : I → X → E) (S : Finset I) (h : ∀ x, c ≤ f x) (x : E) :
    c ≤ pool G S f x := le_avg _ (fun _ => h _)

lemma pool_flip (G : I → X → E) (S : Finset I) (r : E) (f : E → ℝ) :
    flipAvg r (pool G S f) = pool G S (flipAvg r f) := by
  funext x
  unfold flipAvg pool avg
  simp only [← Finset.sum_div,sum_add_distrib]
  simp_rw [add_right_comm x r]
  ring

lemma pool_many (G : I → X → E) (S : Finset I) (r : E) (u : ℕ) (f : E → ℝ) :
    (flipAvg r)^[u] (pool G S f) = pool G S ((flipAvg r)^[u] f) := by
  induction u with
  | zero => rfl
  | succ u ih => rw [Function.iterate_succ_apply',ih,pool_flip,Function.iterate_succ_apply']

lemma pool_insert (G : I → X → E) {i : I} (hi : i ∉ S) (f : E → ℝ) (x : E) :
    pool G (insert i S) f x = avg (fun a => pool G S f (x+G i a)) := by
  let R (z : I → X) := f (x + ∑ j ∈ insert i S, G j (z j))
  have he := Equiv.sum_comp (Layers.exchange i) (fun p : (I → X) × X => R p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simp only [Layers.exchange,Equiv.coe_fn_mk,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at he
  have hu (z : I → X) (a : X) : R (Function.update z i a) =
      f (x + G i a + ∑ j ∈ S, G j (z j)) := by
    unfold R
    rw [sum_insert hi,Function.update_self,← add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (by rintro rfl;exact hi hj)]
  simp_rw [hu] at he
  rw [sum_comm] at he
  unfold pool avg
  rw [← sum_div,he]
  change _ = ((Fintype.card X:ℝ)*∑ z, R z) / _ / _
  have hc : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp
  <;>rfl

end Bulk.RelayShift
