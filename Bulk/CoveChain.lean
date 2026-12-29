module

public import Bulk.CoveIter

/-! # A physical one-body bound with an exponentially discounted remainder -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

open Surf

def rate (L T : ℝ) (i : ℕ) (x y : Space) :=
  periodicHeat L (((i+1:ℕ):ℝ)*(1/T)) (y-x)

lemma rate_nn (hT : 0 < T) (L : ℝ) (i : ℕ) (x y : Space) : 0 ≤ rate L T i x y :=
  periodicHeat_nonneg (by positivity) _ _

lemma strip_val (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n j : ℕ) (p q : Space) :
    strip v L T n j p q =
      ENNReal.ofReal (∑ i ∈ range j, rate L T i p q * (partitionFunction v L T (n+j-i) 0).re) := by
  have hz := Tag.partition_pos hv hL hT
  rw [strip,ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg
    (rate_nn hT _ _ _ _) (hz _).le)]
  refine sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_mul (rate_nn hT _ _ _ _),rate,ofReal_periodicHeat hL (by positivity)]
  rfl

theorem chain_loss {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ a : ℝ, 0 < a ∧ ∀ (L T : ℝ) (n j : ℕ) (x y : Space), 0 < L → 0 < T → T ≤ 1 →
      let Z := fun k => (partitionFunction v L T k 0).re
      Z (n+2*j+1) * (densityMatrix v L T (n+2*j) x y).re ≤
        (∑ i ∈ Finset.range (2*j), (∑' u, heat (((i+1:ℕ):ℝ)*(1/T)) (y-x+period L u)) * Z (n+2*j-i)) +
        Real.exp (-a*√T*j) * (Z (n+1) * ((n+1:ℝ)/L^3)) := by
  obtain ⟨a,ha,hl⟩ := contraction hv hi
  refine ⟨a,ha,?_⟩
  intro L T n j x y hL hT ht Z₀
  change Z₀ (n+2*j+1) * row v L T (n+2*j) x y ≤
    (∑ i ∈ range (2*j), rate L T i x y * Z₀ (n+2*j-i)) + _
  have hz : ∀ k, 0 < Z₀ k := Tag.partition_pos hv hL hT
  have hm : 0 ≤ ∑ i ∈ range (2*j), rate L T i x y * Z₀ (n+2*j-i) :=
    sum_nonneg fun i _ => mul_nonneg (rate_nn hT _ i _ _) (hz _).le
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hm
    (mul_nonneg (Real.exp_pos _).le (mul_nonneg (hz _).le (by positivity))))).mp
  rw [ENNReal.ofReal_mul (hz _).le,ENNReal.ofReal_add hm (by have := hz (n+1); positivity),
    ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_mul (hz _).le]
  have hh := peel hv hL hT ht hl n j x y
  rw [strip_val hv hL hT] at hh
  exact hh

end Bulk.Cove
