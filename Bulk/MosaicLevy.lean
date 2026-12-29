module

public import Bulk.MosaicTest

/-! # Total sampling cost including sources outside the retained tree -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net.Mosaic
open Bulk.Block Bulk.Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m j k : ℕ}
    {G : Network ι V b m} {P R T : Finset ι} {x y z : Point} {a p q ε η : ℝ}

def skipped (G : Network ι V b m) (j : ℕ) (x : Point) :=
  vol b j - (sites G j x).card

lemma skipped_nn (G : Network ι V b m) (j : ℕ) (x : Point) : 0 ≤ skipped G j x :=
  sub_nonneg.mpr (sites_le G j x)

lemma debt_total (h : Refined b m ε) (G : Network ι V b m) (j : ℕ) (x : Point) :
    (∑ z ∈ sites G j x, debt G j x z) ≤
      skipped G j x + (2*ε + charge m) * vol b j := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr G.pos
  have h₁ := deficit_sum h G j x
  have h₂ := mul_le_mul_of_nonneg_right (sites_le G j x)
    (show 0 ≤ charge m by unfold charge; positivity)
  unfold debt
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_div,
    ← avg_sum _ _ (deficit G j x)]
  refine (add_le_add h₂ (div_le_div_of_nonneg_right h₁ (by positivity))).trans ?_
  unfold cap skipped
  field_simp
  exact le_of_eq (by ring)

def levy (G : Network ι V b m) (j : ℕ) (x z : Point) :=
  if z ∈ sites G j x then debt G j x z else 1

lemma levy_nn (G : Network ι V b m) (j : ℕ) (x z : Point) : 0 ≤ levy G j x z := by
  unfold levy
  split
  · exact debt_nn _ _ _ _
  · exact zero_le_one

lemma levy_total (h : Refined b m ε) (G : Network ι V b m) (j : ℕ) (x : Point) :
    (∑ z ∈ descend b j x, levy G j x z) ≤
      2 * skipped G j x + (2*ε + charge m) * vol b j := by
  have hs : sites G j x ⊆ descend b j x := leaves_in _ _ _ _
  rw [← Finset.sum_sdiff hs]
  have he (z) (hz : z ∈ descend b j x \ sites G j x) : levy G j x z = 1 :=
    ite_eq_right (Finset.mem_sdiff.mp hz).2
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset hs,
    Nat.cast_sub (Finset.card_le_card hs),cast_size,mul_one,
    Finset.sum_congr rfl (show ∀ z ∈ sites G j x, levy G j x z = debt G j x z from
      fun _ hz => ite_eq_left hz)]
  change skipped G j x + _ ≤ _
  linarith only [debt_total h G j x]

end Bulk.Net.Mosaic
