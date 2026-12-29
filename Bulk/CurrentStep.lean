module

public import Bulk.CurrentMove

/-! # Accounting for a single step of each trail -/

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

abbrev base (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (π : Perm (Fin n))
    (P : Vec Space n) := (Half.heat hv hL ht n).1 P (P ∘ π)

lemma per_step (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : Credit L s o π P u H (base hv hL ht π P) g) (hr : r < k) (S : Finset (Fin n)) :
    u*(S.card*base hv hL ht π P) ≤
      u*(H*base hv hL ht π P) + ∑ i ∈ S,
        (localCost π k g u (base hv hL ht π P) r i +
          u*(flight hv hL ht s o π P r i + flight hv hL ht s o π P (r+1) i)) := by
  refine with_exceptions S _ _ _ (move_rows h k r S) ?_
  intro i hi he
  by_cases hf : fullTrail π k i
  · refine le_add_left (mul_le_mul_right ?_ _)
    by_cases ha : Inside L (2*s) o (P ((π^r) i))
    · exact le_add_left (flight_ge hv hL ht hf hr fun hb => he ⟨hf,ha,hb⟩)
    exact le_add_right (flight_ge hv hL ht hf hr.le ha)
  rw [localCost,if_neg hf]
  exact le_add_right le_rfl

lemma two_sums (f : ℕ → ℝ≥0∞) (k : ℕ) :
    (∑ r ∈ range k, (f r + f (r+1))) ≤ 2*∑ r ∈ range (k+1), f r := by
  rw [two_mul,sum_add_distrib]
  refine add_le_add (sum_le_sum_of_subset (range_mono k.le_succ)) ?_
  rw [sum_range_succ']
  exact le_add_right le_rfl

lemma across (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : Credit L s o π P u H (base hv hL ht π P) g) (k : ℕ) (S : Finset (Fin n)) :
    let X := base hv hL ht π P
    k*u*(S.card*X) ≤ k*u*(H*X) +
      ((∑ i ∈ S, ∑ r ∈ range k, localCost π k g u X r i) +
        2*u*∑ r ∈ range (k+1), ∑ i ∈ S, flight hv hL ht s o π P r i) := by
  intro X
  have he := sum_le_sum (s:=range k) fun r hr => per_step hv hL ht h (mem_range.mp hr) S
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] at he
  rw [mul_assoc,mul_assoc (k:ℝ≥0∞)]
  refine he.trans (add_le_add le_rfl (add_le_add sum_comm.le ?_))
  rw [mul_comm (2:ℝ≥0∞),mul_assoc]
  apply mul_le_mul_right
  rw [← sum_add_distrib]
  exact two_sums (fun r => ∑ i ∈ S, flight hv hL ht s o π P r i) k

end Bulk.Current
