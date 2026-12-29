module

public import Bulk.CurrentPoints
public import Bulk.LagoonTrace

/-! # Summing over permutations with the starting position kept in the ball -/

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

def starts (L s : ℝ) (o : Space) (P : Vec Space n) : Finset (Fin n) :=
  univ.filter (fun i => Inside L s o (P i))

def pool (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (B : ℝ≥0∞) (F : Space → ℝ≥0∞)
    (k : ℕ) (S : Finset (Fin n)) (P : Vec Space n) :=
  ∑ i ∈ S, wheel hv hL ht B F k i P P

lemma sample_val (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (W : Space → ℝ≥0∞) (s : ℝ) (o : Space) (B : ℝ≥0∞) (F : Space → ℝ≥0∞)
    (k : ℕ) (P : Vec Space n) :
    sample hv hL ht W s o B F k P =
      factors W P * pool hv hL ht B F k (starts L s o P) P := by
  simp only [sample,oneTag,disk,ite_mul,one_mul,zero_mul,← sum_filter,← mul_sum,starts,pool]

lemma sample_0 (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (W : Space → ℝ≥0∞) (s : ℝ) (o : Space) (P : Vec Space n) :
    sample hv hL ht W s o 0 (fun _ => 1) 0 P =
      factors W P * ((starts L s o P).card * symHeat v L t P P) := by
  rw [sample_val]
  simp only [pool,wheel_zero,one_mul,sum_const,nsmul_eq_mul]

lemma pooled (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : Rule hv hL ht s u H) (hh : H ≠ 0) (hb : k*u ≤ 2*B)
    (P : Vec Space (n+1)) (o : Space) (S : Finset (Fin (n+1))) :
    k*u*(S.card*symHeat v L t P P) ≤ k*u*(H*symHeat v L t P P) +
      (2*pool hv hL ht B (fun _ => 1) k S P +
        2*u*∑ r ∈ range (k+1), pool hv hL ht 0 (outside L s o) r S P) := by
  have he := sum_le_sum (s:=univ) fun π _ => points hv hL ht h hh hb π P o S
  simp only [base,sum_add_distrib,← mul_sum,heat_bose] at he
  refine he.trans_eq ?_
  congr 1; congr 1
  · rw [sum_comm]
    rfl
  · rw [sum_comm]
    refine congrArg _ (sum_congr rfl fun r _ => ?_)
    rw [sum_comm]
    rfl

end Bulk.Current
