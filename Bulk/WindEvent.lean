module

public import Bulk.WindWindow

/-! # Probabilities of joint permutation and winding events -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Winding

open MeasureTheory Bulk.Vector Cut
open BoseGas2D.Gas (orbit)
open scoped ENNReal



variable {n : ℕ}

abbrev Event (n : ℕ) := Perm (Fin n) → (Fin n → Fin 3 → ℤ) → Prop

open Classical in
def mark (F : Event n) (g : Move n) : ℝ :=
  if F g.perm g.shift then 1 else 0

open Classical in
def prob (v : Space → ℝ≥0∞) (L T : ℝ) (F : Event n) : ℝ :=
  boseMean v L T n fun π u => if F π u then 1 else 0

variable {v : Space → ℝ≥0∞} {L T : ℝ}

lemma mark_sum (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (F : Event n) :
    Summable fun g : Move n => wt v L (1/T) g * mark F g := by
  refine Summable.of_norm_bounded (wt_summable hv hL (one_div_pos.mpr hT) n).norm fun g => ?_
  unfold mark
  split <;> simp

lemma prob_eq_sum (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (F : Event n) :
    prob v L T F = ((n.factorial:ℝ)⁻¹ * ∑' g : Move n, wt v L (1/T) g * mark F g) /
      (partitionFunction v L T n 0).re := by
  rw [prob,boseMean,sum_move (mark_sum hv hL hT F)]
  simp only [mark]
  refine congrArg (fun q : ℝ => (n.factorial:ℝ)⁻¹ * q / (partitionFunction v L T n 0).re)
    (Finset.sum_congr rfl fun π _ => tsum_congr fun u => ?_)
  exact mul_comm _ (liftTrace v L T π u)

lemma prob_subadditive (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {F G H : Event n} (h : ∀ π u, F π u → G π u ∨ H π u) :
    prob v L T F ≤ prob v L T G + prob v L T H := by
  simp_rw [prob_eq_sum hv hL hT]
  rw [← add_div,← mul_add,← (mark_sum hv hL hT G).tsum_add (mark_sum hv hL hT H)]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Summable.tsum_le_tsum (fun g => ?_) (mark_sum hv hL hT F)
      ((mark_sum hv hL hT G).add (mark_sum hv hL hT H))) (by positivity))
    (Tag.partition_pos hv hL hT n).le
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (wt_pos hv L (by positivity) _)
  have hh := h g.perm g.shift
  unfold mark
  split_ifs <;> norm_num
  tauto

lemma prob_set (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (n : ℕ) (S : Finset (Fin 3 → ℤ)) :
    prob v L T (n:=n) (fun _ u => ∑ i, u i ∈ S) ≤ ∑ w ∈ S, windProb v L T n w := by
  induction S using Finset.induction_on with
  | empty => simp [prob,boseMean]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have hp : prob v L T (n:=n) (fun _ u => ∑ i, u i = a) = windProb v L T n a := by
      unfold prob windProb
      congr 1
      funext π u
      by_cases h : ∑ i, u i = a <;> simp [h]
    rw [← hp]
    refine (prob_subadditive hv hL hT (H:=fun _ u => ∑ i, u i ∈ S) (G:=fun _ u => ∑ i, u i = a)
      (fun _ _ h => Finset.mem_insert.mp h)).trans (add_le_add le_rfl ih)

end Bulk.Winding
