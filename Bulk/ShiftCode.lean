module

public import Bulk.ShiftBox
public import Mathlib.Analysis.Real.Cardinality

/-! # Coding all three integer windings by a single real observable -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open Finset Classical
variable {z : Space} {w : Fin 3 → ℤ} {D J H t : ℝ}

lemma miss (F : (Fin 3 → ℤ) → ℝ) : ∃ x, ∀ u, F u ≠ x := by
  by_contra! h
  have e : Set.range F = Set.univ := Set.eq_univ_of_forall h
  have h' := Set.countable_range F
  rw [e] at h'
  exact Set.not_countable_univ h'

lemma coding : ∃ z : Space, Function.Injective (code z) := by
  obtain ⟨x,hx⟩ := miss (fun u => -(u 0 : ℝ) / u 1)
  obtain ⟨y,hy⟩ := miss (fun u => -((u 0 : ℝ)+x*u 1) / u 2)
  let z : Space := WithLp.toLp 2 ![1,x,y]
  have zero (u : Fin 3 → ℤ) (h : code z u = 0) : u = 0 := by
    simp [code,z,Fin.sum_univ_succ] at h
    have h₂ : (u 2:ℝ) = 0 := by
      by_contra hn
      exact hy u ((div_eq_iff hn).mpr (by linarith))
    have h₁ : (u 1:ℝ) = 0 := by
      by_contra hn
      rw [h₂,mul_zero] at h
      exact hx u ((div_eq_iff hn).mpr (by linarith))
    have h₀ : (u 0:ℝ) = 0 := by simpa [h₁,h₂] using h
    funext i
    fin_cases i
    · exact_mod_cast h₀
    · exact_mod_cast h₁
    · exact_mod_cast h₂
  refine ⟨z,fun u v huv => sub_eq_zero.mp (zero (u-v) ?_)⟩
  simpa [code,mul_sub,sum_sub_distrib] using sub_eq_zero.mpr huv

def inside (D : ℝ) (v : Fin 3 → ℤ) : Prop := ∀ i, |(v i:ℝ)| ≤ D
def near (z : Space) (D : ℝ) := code z '' {v | inside D v}
def price (z : Space) (w : Fin 3 → ℤ) (D J t : ℝ) :=
  (if t ∈ near z D then 0 else 1) + (if t = code z w then J else 0)

lemma price_meas : Measurable (price z w D J) := by
  have h : (near z D).Countable := (Set.countable_univ.mono (Set.subset_univ _)).image _
  exact (Measurable.ite h.measurableSet measurable_const measurable_const).add
    (Measurable.ite (measurableSet_singleton _) measurable_const measurable_const)

lemma price_nn (hJ : 0 ≤ J) (t : ℝ) : 0 ≤ price z w D J t := by
  unfold price
  split_ifs <;> positivity

lemma price_le (hJ : 0 ≤ J) (t : ℝ) : price z w D J t ≤ 1+J := by
  unfold price
  split_ifs <;> linarith

lemma price_zero (hz : Function.Injective (code z)) (hw : w ≠ 0) (hD : 0 ≤ D) :
    price z w D J 0 = 0 := by
  have ht : code z 0 = 0 := by simp [code]
  have h : 0 ∈ near z D := ⟨0,by simpa [inside] using hD,ht⟩
  have hn : 0 ≠ code z w := fun e => hw (hz (e.symm.trans ht.symm))
  simp [price,h,hn]

end Bulk.RelayShift
