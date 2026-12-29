module

public import Bulk.CurrentPay

/-! # Combining the geometric bound with the prefix count -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Current
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}
open Lagoon
variable {π : Perm (Fin n)} {u w M H : ℝ≥0∞} {g : Fin n → ℝ≥0∞}

def Rule (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (s : ℝ) (u H : ℝ≥0∞) : Prop :=
  ∀ {n : ℕ} (π : Perm (Fin (n+1))) (P : Vec Space (n+1)) (o : Space)
    (S : Finset (Fin (n+1))), (∀ i ∈ S, useful L s o π P i) → H ≤ S.card →
    (1+u)*(S.card*base hv hL ht π P) ≤ ∑ i ∈ S, (release hv hL ht i).1 P (P ∘ π)

lemma rule_of_local (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (h : Local hv a C)
    (ha : 0 < a) (hd : 0 < d) (hd' : d ≤ 1) (hl : √t ≤ L) (hs : √t ≤ s)
    (hm : 32 ≤ d*t*√t) (hu : d*t ≤ 1) :
    Rule hv hL ht s (ENNReal.ofReal (a*(d*t))) (ENNReal.ofReal (C*d*(2*s)^3)) := by
  intro n π P o S hx hS
  rw [← ENNReal.ofReal_natCast,ENNReal.ofReal_le_ofReal_iff (by positivity)] at hS
  have he := h hL ht hd hd' hl (s:=2*s) (by linarith [Real.sqrt_nonneg t]) hm hu o S
    P (P ∘ π) hS (fun i hi => (hx i hi).1) (fun i hi => (hx i hi).2)
  rwa [ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one] at he

lemma points (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : Rule hv hL ht s u H) (hh : H ≠ 0) (hb : k*u ≤ 2*B)
    (π : Perm (Fin (n+1))) (P : Vec Space (n+1)) (o : Space) (S : Finset (Fin (n+1))) :
    let X := base hv hL ht π P
    k*u*(S.card*X) ≤ k*u*(H*X) +
      (2*(∑ i ∈ S, prize hv hL ht B (fun _ => 1) k π i P (P ∘ π)) +
        2*u*∑ r ∈ range (k+1), ∑ i ∈ S, flight hv hL ht s o π P r i) := by
  intro X
  by_cases hK : X = ∞
  · refine le_add_right (mul_le_mul_right ?_ _)
    rw [hK,ENNReal.mul_top hh];exact le_top
  choose g he using fun i => exists_add_of_le (release_ge hv hL ht i P (P ∘ π))
  have hg : Credit L s o π P u H X g := by
    intro A ha
    rcases le_total H (A.card:ℝ≥0∞) with hm|hm
    · exact le_add_left (extract hK he (h π P o A ha hm))
    exact le_add_right (mul_le_mul_right (mul_le_mul_left hm _) _)
  rw [mul_sum]
  exact (across hv hL ht hg k S).trans (add_le_add le_rfl
    (add_le_add (sum_le_sum fun i _ => pay_row hv hL ht hK he hb i) le_rfl))

end Bulk.Current
