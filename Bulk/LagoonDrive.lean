module

public import Bulk.LagoonWeight

/-! # Open and closed branches for a succession of free steps -/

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

def drive (L t : ℝ) (F : Space → ℝ≥0∞) : ℕ → Space → ℝ≥0∞
  | 0 => F
  | k+1 => fun p => ∫⁻ y in cell L, hop L (((k+1:ℕ):ℝ)*t) p y * F y

def turns (L t : ℝ) (k : ℕ) (p q : Space) :=
  ∑ j ∈ range k, hop L (((j+1:ℕ):ℝ)*t) p q

lemma turns_step (hL : 0 < L) (ht : 0 < t) (k : ℕ) (p q : Space) :
    turns L t (k+1) p q = hop L t p q + ∫⁻ z in cell L, hop L t p z * turns L t k z q := by
  rw [turns,sum_range_succ',add_comm,Nat.zero_add,Nat.cast_one,one_mul]
  congr 1
  simp only [turns,mul_sum]
  rw [lintegral_finsetSum _ (fun i _ => by fun_prop)]
  refine sum_congr rfl fun i _ => ?_
  rw [lintegral_hop_mul_hop hL ht (by positivity)]
  congr 1;push_cast;ring

lemma drive_step (hL : 0 < L) (ht : 0 < t) (hF : Measurable F) (k : ℕ) (p : Space) :
    drive L t F (k+1) p = ∫⁻ z in cell L, hop L t p z * drive L t F k z := by
  cases k with
  | zero => simp [drive]
  | succ k =>
    simp only [drive]
    simp_rw [← lintegral_const_mul' _ _ (show hop L t p _ ≠ ∞ from pheat_ne_top hL ht _)]
    rw [lintegral_lintegral_swap (by fun_prop)]
    refine lintegral_congr fun y => ?_
    simp_rw [← mul_assoc]
    rw [lintegral_mul_const _ (by fun_prop),lintegral_hop_mul_hop hL ht (by positivity)]
    congr 2;push_cast;ring

end Bulk.Lagoon
