module

public import Bulk.LagoonWheel

/-! # Following the endpoint after one step of the permutation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lagoon
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}

lemma closes (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (B : ℝ≥0∞) (F : Space → ℝ≥0∞) (k : ℕ)
    (P : Vec Space n) (p q : Space) (τ : Perm (Fin n)) :
    prize hv hL ht B F (k+1) (Cove.extend τ) 0 (put p P) (put q P ∘ Cove.extend τ) ≤
      (B + F q) * hop L t p q * (Half.heat hv hL ht n).1 P (P ∘ τ) := by
  have he : Cove.extend τ 0 = 0 := by simp [Cove.extend]
  have hp : price B F (Cove.extend τ) (k+1) 0 (put p P) (put q P ∘ Cove.extend τ) ≤ B + F q := by
    unfold price
    split
    · have hh : ∀ m : ℕ, (Cove.extend τ ^ m) 0 = 0 := by
        intro m;induction m with
        | zero => simp
        | succ m ih => rw [pow_succ',Perm.mul_apply,ih,he]
      rw [lastPos,hh,Function.comp_apply,he,put_zero]
      exact le_add_left le_rfl
    exact le_add_right le_rfl
  rw [prize,trail_fixed _ he,extend_put,masked_split hv hL ht (mem_singleton_self _),
    lower_one,masked_empty,drop_put,drop_put,put_zero,put_zero,← mul_assoc]
  rw [extend_put] at hp
  exact mul_le_mul_left (mul_le_mul_left hp _) _

def outward (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (B : ℝ≥0∞) (F : Space → ℝ≥0∞) (k : ℕ)
    (p q : Space) (i : Fin n) (P : Vec Space n) :=
  hop L t p (P i) * wheel hv hL ht B F k i P (Function.update P i q)

lemma outward_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (B : ℝ≥0∞) (hF : Measurable F) (k : ℕ)
    (p q : Space) (i : Fin n) : Measurable (outward hv hL ht B F k p q i) := by
  unfold outward
  refine Measurable.mul (by fun_prop) (wheel_meas hv hL ht B hF k i measurable_id ?_)
  apply measurable_pi_lambda
  intro l
  by_cases he : l = i
  · subst l; simp
  simp only [Function.update_of_ne he]
  fun_prop

lemma continues (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (B : ℝ≥0∞) (F : Space → ℝ≥0∞) (k : ℕ)
    (P : Vec Space n) (p q : Space) (i : Fin n) (τ : Perm (Fin n)) :
    prize hv hL ht B F (k+1) (front i τ) 0 (put p P) (put q P ∘ front i τ) =
      hop L t p (P i) * prize hv hL ht B F k τ i P (Function.update P i q ∘ τ) := by
  have hz : 0 ∈ trail (front i τ) 0 (k+1) := by rw [trail_succ]; simp
  have he : drop (put q P ∘ front i τ) = Function.update P i q ∘ τ := by
    rw [← jump]
    funext l
    simp [front,drop]
  have hq : (put q P ∘ front i τ) 0 = P i := by simp
  rw [prize,price_front _ _ _ _ _ _ _ _ hq,masked_split hv hL ht hz,he,lower_trail,drop_put,
    Function.comp_apply,front_zero,put_succ,put_zero,mul_left_comm]
  rfl

lemma next_bound (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (B : ℝ≥0∞) (F : Space → ℝ≥0∞) (k : ℕ)
    (P : Vec Space n) (p q : Space) :
    wheel hv hL ht B F (k+1) 0 (put p P) (put q P) ≤
      (B + F q) * hop L t p q * symHeat v L t P P + ∑ i, outward hv hL ht B F k p q i P := by
  rw [wheel,← Equiv.sum_comp Perm.decomposeFin.symm,Fintype.sum_prod_type,
    Fin.sum_univ_succ,← heat_bose hv hL ht,mul_sum]
  refine add_le_add (sum_le_sum fun τ _ => closes hv hL ht B F k P p q τ) (le_of_eq ?_)
  refine sum_congr rfl fun i _ => ?_
  rw [outward,wheel,mul_sum]
  exact sum_congr rfl fun τ _ => continues hv hL ht B F k P p q i τ

end Bulk.Lagoon
