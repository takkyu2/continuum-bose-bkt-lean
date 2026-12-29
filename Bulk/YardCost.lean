module

public import Bulk.YardLight

/-! # The exterior exposure decreases when the movable set grows -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Yard
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}


def fee (L h r : ℝ) (k : ℕ) (x : Space) (P : Paths n j) (I : Finset (Fin n)) :=
  ∑ u : Fin (k+1), ∑ i ∈ I, h * visit L h r x u (P i)

lemma fee_mono (hh : 0 < h) (hs : I ⊆ J) (L r : ℝ) (k : ℕ) (x : Space) (P : Paths n j) :
    fee L h r k x P I ≤ fee L h r k x P J := by
  refine sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => ?_
  exact mul_nonneg hh.le (visit_nn ..)

lemma fee_eq (L h r : ℝ) (k : ℕ) (x : Space) (hs : ∀ i ∈ I, P i = Q i) :
    fee L h r k x P I = fee L h r k x Q I := by
  exact sum_congr rfl fun _ _ => sum_congr rfl fun i hi => by rw [hs i hi]

lemma fee_le (hh : 0 < h) (L r : ℝ) (k : ℕ) (x : Space) (P : Paths n j)
    (I : Finset (Fin n)) :
    fee L h r k x P I ≤ hazard L h r (k+1) x P :=
  fee_mono hh (subset_univ I) L r k x P

def listOut (I : Finset (Fin n)) (P : Paths n j) : Paths I.card j := fun a => P (Fen.index I a)

lemma fee_list (L h r : ℝ) (k : ℕ) (x : Space) (P : Paths n j) (I : Finset (Fin n)) :
    fee L h r k x P I = hazard L h r (k+1) x (listOut I P) := by
  refine sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_attach]
  exact (Fintype.sum_equiv (Fen.index I) _ _ (fun _ => rfl)).symm

end Bulk.Yard
