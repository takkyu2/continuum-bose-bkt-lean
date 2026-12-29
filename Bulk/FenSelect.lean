module

public import Bulk.MarshCapped

/-! # Reindexing the balls of an exceptional subfamily -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fen
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin Marsh Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}

def index (S : Finset (Fin m)) : Fin S.card ≃ S :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm

def selectB (O : Fin m → Space) (S : Finset (Fin m)) (j : Fin S.card) :=
  O (index S j)

lemma sum_select {E : Type} [AddCommMonoid E] (O : Fin m → Space) (S : Finset (Fin m))
    (g : Space → E) : (∑ j, g (selectB O S j)) = ∑ i ∈ S, g (O i) := by
  conv_rhs => rw [← Finset.sum_attach]
  exact Fintype.sum_equiv (index S) _ _ (fun _ => rfl)

lemma smaller (h : Separated L R O) (S : Finset (Fin m)) :
    Separated L R (selectB O S) := by
  intro p
  rw [sum_select O S (fun o => disk L (4*R) o p)]
  exact (sum_le_sum_of_subset (subset_univ S)).trans (h p)

def population (L R : ℝ) (O : Fin m → Space) (P : Vec Space n) := ∑ j, num L R (O j) P

def capacity (L R b : ℝ) (O : Fin m → Space) (P : Vec Space n) := ∑ j, rank L R b (O j) P

def shortage (L R b : ℝ) (O : Fin m → Space) : Score :=
  fun _ P => population L R O P - capacity L R b O P

lemma pop_sum (L R : ℝ) (O : Fin m → Space) (P : Vec Space n) :
    population L R O P = ∑ i, ∑ j, indicator L R (O j) (P i) := by
  unfold population num indicator
  exact sum_comm

lemma pop_cloud (h : Separated L R O) (hR : 0 < R) (P : Vec Space n) :
    population L R O P ≤ ∑ i, Cane.field L R O (P i) := by
  rw [pop_sum]
  refine sum_le_sum fun i _ => ?_
  apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ Cane.field L R O (P i) from ENNReal.toReal_nonneg)).mp
  rw [← field_val h hR, ENNReal.ofReal_sum_of_nonneg
    (by intro j _;unfold indicator;split <;>simp)]
  refine le_trans ?_ (cover hR L O (P i))
  exact sum_le_sum fun j _ => by unfold indicator disk;split <;>simp

lemma pop_meas (L R : ℝ) (O : Fin m → Space) (n : ℕ) :
    Measurable (population L R O (n:=n)) :=
  Finset.measurable_sum _ (fun j _ => num_meas _ _ _ _)

end Bulk.Fen
