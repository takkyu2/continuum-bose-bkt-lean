module

public import Bulk.CurrentRows

/-! # Applying the local estimate to a translate along a permutation -/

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

def useful (L s : ℝ) (o : Space) (π : Perm (Fin n)) (P : Vec Space n) (i : Fin n) :=
  Inside L (2*s) o (P i) ∧ Inside L (2*s) o (P (π i))

def Credit (L s : ℝ) (o : Space) (π : Perm (Fin n)) (P : Vec Space n)
    (u H K : ℝ≥0∞) (g : Fin n → ℝ≥0∞) : Prop :=
  ∀ S : Finset (Fin n), (∀ i ∈ S, useful L s o π P i) →
    u*(S.card*K) ≤ u*(H*K) + ∑ i ∈ S, g i

lemma move_rows (h : Credit L s o π P u H K g) (k r : ℕ) (S : Finset (Fin n)) :
    let A := S.filter (eligible L s o π P k r)
    u*(A.card*K) ≤ u*(H*K) + ∑ i ∈ A, localCost π k g u K r i := by
  intro A
  have hh : ∀ l ∈ A.image (π^r), useful L s o π P l := by
    intro l hl
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    obtain ⟨_,ha,hb⟩ := (mem_filter.mp hi).2
    rw [pow_succ',Perm.mul_apply] at hb
    exact ⟨ha,hb⟩
  have he := h _ hh
  rw [card_image_of_injective _ (π^r).injective,sum_image (π^r).injective.injOn] at he
  refine he.trans_eq (congrArg (_ + ·) (sum_congr rfl fun i hi => ?_))
  rw [localCost,if_pos (mem_filter.mp hi).2.1]

def flight (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (s : ℝ) (o : Space)
    (π : Perm (Fin n)) (P : Vec Space n) (r : ℕ) (i : Fin n) :=
  prize hv hL ht 0 (outside L s o) r π i P (P ∘ π)

lemma flight_ge (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hf : fullTrail π k i)
    (hr : r ≤ k) (he : ¬Inside L (2*s) o (P ((π^r) i))) :
    (Half.heat hv hL ht n).1 P (P ∘ π) ≤ flight hv hL ht s o π P r i := by
  rw [flight,prize,price_diag,if_pos (Lagoon.shorter hf hr),outside,if_neg he,one_mul]
  exact masked_ge hv hL ht _ _ _

end Bulk.Current
