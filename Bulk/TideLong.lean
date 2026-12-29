module

public import Bulk.TideUnion

/-! # Long cycles retained in a single separated set of real labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tide
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin Marsh Shoal Fen
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}
    {f : Space → ℝ} {π : Perm (Fin n)} {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

open Classical

def Plenty (L R b x : ℝ) (O : Fin m → Space) (k : ℕ) (π : Perm (Fin n)) (P : Vec Space n) :=
  ∃ S : Finset (Fin n), x ≤ S.card ∧ ∀ i ∈ S, k < (orbit π i).card ∧
    (∃ j, Inside L (2*R) (O j) (P i)) ∧ ∀ l ∈ S, i ≠ l → b ≤ torusNorm L (P l-P i)

def miss (L R b x : ℝ) (O : Fin m → Space) (k : ℕ) (π : Perm (Fin n)) (P : Vec Space n) : ℝ≥0∞ :=
  if Plenty L R b x O k π P then 0 else 1

lemma retain (h : Separated L R O) (hR : 0 < R) (hb : b ≤ 2*R)
    (hc : x+Shore.total k (zone L R O) π P ≤ capacity L R b O P) :
    Plenty L R b x O k π P := by
  obtain ⟨S,hS,hp⟩ := packed h hR hb P
  let U := S.filter fun i => k < (orbit π i).card
  refine ⟨U,?_,fun i hi => ⟨(mem_filter.mp hi).2,(hp i (mem_filter.mp hi).1).1,
    fun l hl => (hp i (mem_filter.mp hi).1).2 l (mem_filter.mp hl).1⟩⟩
  have he : (S.card:ℝ) ≤ U.card + Shore.total k (zone L R O) π P := by
    have ht : (U.card:ℝ) = ∑ i ∈ S, if k < (orbit π i).card then (1:ℝ) else 0 := by
      rw [← sum_filter];simp [U]
    rw [ht,Shore.total]
    refine le_trans ?_ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => show 0 ≤ Shore.score k (zone L R O) π i P by
        unfold Shore.score;split;exact Dune.wells_nn _ _ _ _;exact le_rfl)))
    rw [← sum_add_distrib]
    convert sum_le_sum (s:=S) (f:=fun _ => (1:ℝ)) (g:=fun i =>
      (if k < (orbit π i).card then 1 else 0) + Shore.score k (zone L R O) π i P)
      (fun i hi => ?_) using 1
    · simp
    obtain ⟨j,hj⟩ := (hp i hi).1
    by_cases hj' : (orbit π i).card ≤ k
    · simp [Shore.score,hj',not_lt.mpr hj',zone_one h hR hj]
    simp [Shore.score,hj',lt_of_not_ge hj']
  linarith

lemma enough (h : Separated L R O) (hR : 0 < R) (hb : b ≤ 2*R)
    (hp : 3*x ≤ ∑ i, zone L R O (P i)) (hf : shortage L R b O n P ≤ x)
    (hs : Shore.total k (zone L R O) π P ≤ x) : Plenty L R b x O k π P := by
  apply retain h hR hb
  simp_rw [zone_at] at hp
  unfold shortage at hf
  rw [pop_sum] at hf
  linarith

end Bulk.Tide
