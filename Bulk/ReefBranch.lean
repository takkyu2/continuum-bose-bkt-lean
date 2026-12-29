module

public import Bulk.ReefSource

/-! # Exact continuation and the cost of closing the first cycle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S U : Finset (Fin n)} {i l : Fin n}

lemma closes (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (k : ℕ)
    (P : Vec Space n) (p q : Space) (τ : Perm (Fin n)) :
    marked hv hL ht (k+1) (Cove.extend τ) 0 (put p P) (put q P ∘ Cove.extend τ) ≤
      2 * hop L t p q * (Half.heat hv hL ht n).1 P (P ∘ τ) := by
  have he : Cove.extend τ 0 = 0 := by simp [Cove.extend]
  rw [marked,trail_fixed _ he,extend_put,masked_split hv hL ht (mem_singleton_self _),
    lower_one,masked_empty,drop_put,drop_put,put_zero,put_zero,← mul_assoc]
  exact mul_le_mul_left (mul_le_mul_left (fee_le _ _ _) _) _

def outward (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (k : ℕ)
    (p q : Space) (i : Fin n) (P : Vec Space n) :=
  hop L t p (P i) * spokes hv hL ht k i P (Function.update P i q)

lemma outward_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (k : ℕ)
    (p q : Space) (i : Fin n) : Measurable (outward hv hL ht k p q i) := by
  unfold outward
  refine Measurable.mul (by fun_prop) (spokes_meas hv hL ht k i measurable_id ?_)
  apply measurable_pi_lambda
  intro l
  by_cases he : l = i
  · subst l; simp
  simp only [Function.update_of_ne he]
  fun_prop

lemma continues (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (k : ℕ)
    (P : Vec Space n) (p q : Space) (i : Fin n) (τ : Perm (Fin n)) :
    marked hv hL ht (k+1) (front i τ) 0 (put p P) (put q P ∘ front i τ) =
      hop L t p (P i) * marked hv hL ht k τ i P (Function.update P i q ∘ τ) := by
  have hz : 0 ∈ trail (front i τ) 0 (k+1) := by rw [trail_succ]; simp
  have he : drop (put q P ∘ front i τ) = Function.update P i q ∘ τ := by
    rw [← jump]
    funext l
    simp [front,drop]
  rw [marked,fee_front,masked_split hv hL ht hz,he,lower_trail,drop_put,
    Function.comp_apply,front_zero,put_succ,put_zero,mul_left_comm]
  rfl

lemma next_bound (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (k : ℕ)
    (P : Vec Space n) (p q : Space) :
    spokes hv hL ht (k+1) 0 (put p P) (put q P) ≤
      2 * hop L t p q * symHeat v L t P P + ∑ i, outward hv hL ht k p q i P := by
  rw [spokes,← Equiv.sum_comp Perm.decomposeFin.symm,Fintype.sum_prod_type,
    Fin.sum_univ_succ,← heat_bose hv hL ht,mul_sum]
  refine add_le_add (sum_le_sum fun τ _ => closes hv hL ht k P p q τ) (le_of_eq ?_)
  refine sum_congr rfl fun i _ => ?_
  rw [outward,spokes,mul_sum]
  exact sum_congr rfl fun τ _ => continues hv hL ht k P p q i τ

end Bulk.Reef
