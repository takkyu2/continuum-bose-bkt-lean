module

public import Bulk.FenSelect

/-! # Removing the cutoff on the population of each ball -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fen
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin Marsh Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}

def overflow (L R K : ℝ) (O : Fin m → Space) (P : Vec Space n) :=
  ∑ j, max 0 (num L R (O j) P - K)

lemma untrim (K : ℝ) {x y : ℝ} (hy : 0 ≤ y) :
    x - y ≤ trim (2*K) x y + 2 * max 0 (x-K) := by
  rw [trim,← min_add_add_right]
  refine le_min (le_add_of_nonneg_right (mul_nonneg (by norm_num) (le_max_left _ _))) ?_
  have hh := le_max_right 0 (2*K-x)
  linarith [le_max_right 0 (x-K)]

lemma uncap (L R K b : ℝ) (O : Fin m → Space) (P : Vec Space n) :
    shortage L R b O n P ≤ damage L R b (2*K) O n P + 2 * overflow L R K O P := by
  unfold shortage population capacity damage loss overflow
  rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun j _ => untrim _ (rank_nn _ _ _ _ _)

lemma over_eq (L R K : ℝ) (O : Fin m → Space) (P : Vec Space n) :
    ∃ S : Finset (Fin m),
      overflow L R K O P = population L R (selectB O S) P - S.card*K := by
  let S := univ.filter fun j => K ≤ num L R (O j) P
  refine ⟨S,?_⟩
  unfold population
  rw [sum_select O S (fun o => num L R o P),← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  unfold S overflow
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  split
  · exact max_eq_right (by linarith)
  exact max_eq_left (by linarith)

def penalty (L R a K : ℝ) (O : Fin m → Space) (S : Finset (Fin m)) (P : Vec Space n) :=
  fac (2*a*(population L R (selectB O S) P-S.card*K))

lemma split_weight (ha : 0 ≤ a) (L R K b : ℝ) (O : Fin m → Space) (P : Vec Space n) :
    fac ((a/2)*shortage L R b O n P) ≤
      fac (a*damage L R b (2*K) O n P) + ∑ S, penalty L R a K O S P := by
  obtain ⟨S,he⟩ := over_eq L R K O P
  have hh := uncap L R K b O P
  rcases le_total (2*overflow L R K O P) (damage L R b (2*K) O n P) with h|h
  · apply le_add_right
    exact fac_le.mpr (by nlinarith)
  refine le_add_left (le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ S)))
  rw [penalty,← he,fac_le]
  nlinarith

end Bulk.Fen
