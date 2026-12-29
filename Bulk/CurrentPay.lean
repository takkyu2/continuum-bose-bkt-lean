module

public import Bulk.CurrentStep

/-! # Paying for all distinct rows by the release of one prefix -/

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
variable {u : ℝ≥0∞}

lemma pay_row (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    {π : Perm (Fin (n+1))} {P : Vec Space (n+1)} {g : Fin (n+1) → ℝ≥0∞}
    (hK : base hv hL ht π P ≠ ∞)
    (he : ∀ l, (release hv hL ht l).1 P (P ∘ π) = base hv hL ht π P + g l)
    (hb : k*u ≤ 2*B) (i : Fin (n+1)) :
    ∑ r ∈ range k, localCost π k g u (base hv hL ht π P) r i ≤
      2*prize hv hL ht B (fun _ => 1) k π i P (P ∘ π) := by
  rw [prize,price_diag]
  by_cases hi : fullTrail π k i
  · simp only [localCost,hi,if_true,one_mul]
    rw [← sum_over_trail π k ((mem_rows π k i).mpr hi)]
    exact le_add_left le_rfl |>.trans
      (distribute hK he (masked_count hv hL ht P (P ∘ π) (trail π i k)))
  simp only [localCost,hi,if_false,sum_const,card_range,nsmul_eq_mul]
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul' hb (masked_ge hv hL ht _ _ _)

end Bulk.Current
