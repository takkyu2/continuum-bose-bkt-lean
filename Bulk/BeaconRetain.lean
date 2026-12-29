module

public import Bulk.BeaconFine

/-! # Retaining a tested row in both sparse expansions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn.Beacon
open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J b m k N : ℕ} {X : Par} {p q ε η D H r : ℝ}
    {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j}


def retain (q : ℝ) := ENNReal.ofReal ((1-q)^2)

lemma keep {u : Finset (Fin n) → ℝ≥0∞} {i : Fin n}
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : ∑ S ∈ G.powerset with i ∈ S, u S ≤ ENNReal.ofReal q * ∑ S ∈ G.powerset, u S)
    (hf : ∑ S ∈ G.powerset, u S ≠ ∞) :
    ENNReal.ofReal (1-q) * ∑ S ∈ G.powerset, u S ≤
      ∑ S ∈ G.powerset with i ∉ S, u S := by
  apply (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
    (a:=ENNReal.ofReal q * ∑ S ∈ G.powerset, u S)).mp
  rw [← add_mul,← ENNReal.ofReal_add hq (sub_nonneg.mpr hq'),add_sub_cancel,
    ENNReal.ofReal_one,one_mul]
  exact (Finset.sum_filter_add_sum_filter_not G.powerset (fun S => i ∈ S) u).symm.trans_le
    (add_le_add h le_rfl)

def weightSum (G : Finset (Fin n)) (u v : Finset (Fin n) → ℝ≥0∞)
    (E : Finset (Fin n) → Finset (Fin n) → Finset (Fin n)) :=
  ∑ S ∈ G.powerset, ∑ T ∈ G.powerset, u S * v T * (E S T).card

lemma keep_both {u v : Finset (Fin n) → ℝ≥0∞} {C : Finset (Fin n)}
    {E : Finset (Fin n) → Finset (Fin n) → Finset (Fin n)}
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hu : ∀ i ∈ C, ∑ S ∈ G.powerset with i ∈ S, u S ≤ ENNReal.ofReal q * ∑ S ∈ G.powerset, u S)
    (hv : ∀ i ∈ C, ∑ T ∈ G.powerset with i ∈ T, v T ≤ ENNReal.ofReal q * ∑ T ∈ G.powerset, v T)
    (he : ∀ i ∈ C, ∀ S ∈ G.powerset, ∀ T ∈ G.powerset, i ∉ S → i ∉ T → i ∈ E S T)
    (hf : (∑ S ∈ G.powerset, u S) * (∑ T ∈ G.powerset, v T) ≠ ∞) :
    (retain q * C.card) * ((∑ S ∈ G.powerset, u S) * (∑ T ∈ G.powerset, v T)) ≤
      weightSum G u v E := by
  by_cases hz : ∑ S ∈ G.powerset, u S = 0
  · rw [hz,zero_mul,mul_zero]; exact zero_le
  by_cases hy : ∑ T ∈ G.powerset, v T = 0
  · rw [hy,mul_zero,mul_zero]; exact zero_le
  have fu : ∑ S ∈ G.powerset, u S ≠ ∞ := fun h => hf (by rw [h,ENNReal.top_mul hy])
  have fv : ∑ T ∈ G.powerset, v T ≠ ∞ := fun h => hf (by rw [h,ENNReal.mul_top hz])
  have h (i) (hi : i ∈ C) :
      retain q * ((∑ S ∈ G.powerset, u S) * (∑ T ∈ G.powerset, v T)) ≤
        ∑ S ∈ G.powerset, ∑ T ∈ G.powerset, if i ∈ E S T then u S * v T else 0 := by
    unfold retain
    rw [ENNReal.ofReal_pow (sub_nonneg.mpr hq'),sq,mul_mul_mul_comm]
    refine (mul_le_mul' (keep hq hq' (hu i hi) fu) (keep hq hq' (hv i hi) fv)).trans ?_
    rw [Finset.sum_mul_sum,Finset.sum_filter]
    refine Finset.sum_le_sum fun S hS => ?_
    by_cases hs : i ∈ S
    · rw [ite_eq_right (not_not.mpr hs)]
      exact zero_le
    rw [ite_eq_left hs,Finset.sum_filter]
    refine Finset.sum_le_sum fun T hT => ?_
    by_cases ht : i ∈ T
    · rw [ite_eq_right (not_not.mpr ht)]
      exact zero_le
    rw [ite_eq_left ht,ite_eq_left (he i hi S hS T hT hs ht)]
  refine le_trans ?_ (le_trans (Finset.sum_le_sum h) ?_)
  · rw [Finset.sum_const,nsmul_eq_mul,mul_comm _ (C.card:ℝ≥0∞),mul_assoc]
  rw [Finset.sum_comm,weightSum]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun T _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_right (Nat.cast_le.mpr (Finset.card_le_card fun i hi =>
    (Finset.mem_filter.mp hi).2)) _

end Bulk.Turn.Beacon
