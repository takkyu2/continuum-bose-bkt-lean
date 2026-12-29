module

public import Bulk.LagoonBase

/-! # Returning to all starts from the rows which stay in the doubled ball -/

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

lemma with_exceptions (S : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p]
    (f e : Fin n → ℝ≥0∞)
    (h : u*((S.filter p).card*K) ≤ u*(H*K) + ∑ i ∈ S.filter p, f i)
    (he : ∀ i ∈ S, ¬p i → u*K ≤ f i + e i) :
    u * (S.card*K) ≤ u*(H*K) + ∑ i ∈ S, (f i + e i) := by
  rw [← card_filter_add_card_filter_not (s:=S) (p:=p),Nat.cast_add,add_mul,mul_add,
    ← sum_filter_add_sum_filter_not S p,← add_assoc (u * (H*K))]
  refine add_le_add (h.trans (add_le_add le_rfl (sum_le_sum fun i _ => le_add_right le_rfl))) ?_
  rw [mul_left_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => he i (mem_filter.mp hi).1 (mem_filter.mp hi).2

def eligible (L s : ℝ) (o : Space) (π : Perm (Fin n)) (P : Vec Space n) (k r : ℕ)
    (i : Fin n) : Prop :=
  fullTrail π k i ∧ Inside L (2*s) o (P ((π^r) i)) ∧ Inside L (2*s) o (P ((π^(r+1)) i))

instance (π : Perm (Fin n)) (P : Vec Space n) (k r : ℕ) (i : Fin n) :
    Decidable (eligible L s o π P k r i) := by unfold eligible;infer_instance

def localCost (π : Perm (Fin n)) (k : ℕ) (g : Fin n → ℝ≥0∞) (u K : ℝ≥0∞)
    (r : ℕ) (i : Fin n) := if fullTrail π k i then g ((π^r) i) else u*K

end Bulk.Current
