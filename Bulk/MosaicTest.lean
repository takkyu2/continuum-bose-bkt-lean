module

public import Bulk.MosaicInsert

/-! # From a weight on one transition to a test against all designated outputs -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net.Mosaic
open Bulk.Block Bulk.Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m j k : ℕ}
    {G : Network ι V b m} {P R T : Finset ι} {x y z : Point} {a p q ε η : ℝ}

def outgoing (G : Network ι V b m) (z : Point) := Finset.univ.filter fun i => G.tail i = G.root z

lemma out_level (G : Network ι V b m) (z : Point) : Level G.tail (outgoing G z) :=
  fun _ hi _ ht => (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp ht).2.symm

lemma label_out (hz : G.primary 0 z) (l : Slot m) : G.label z l ∈ outgoing G z :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,G.source z hz l⟩

lemma out_card (hz : G.primary 0 z) : 32*(m:ℝ) ≤ (outgoing G z).card := by
  have hi : Function.Injective (G.label z) := fun _ _ h => (G.inj z hz z hz _ _ h).2
  have h := Finset.card_le_card (Finset.image_subset_iff.mpr (fun l _ => label_out hz l) :
    Finset.univ.image (G.label z) ⊆ outgoing G z)
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ,slot_card] at h
  exact_mod_cast h

def debt (G : Network ι V b m) (j : ℕ) (x z : Point) :=
  charge m + avg G.weight (deficit G j x z) / (32*m)

lemma debt_nn (G : Network ι V b m) (j : ℕ) (x z : Point) : 0 ≤ debt G j x z :=
  add_nonneg (by unfold charge; positivity) (div_nonneg
    (G.unit.nonneg (deficit_nn G j x z)) (by positivity))

variable {i : ι} {f : Perm ι → ℝ}

lemma local_test (hz : G.primary 0 z) (hi : i ∈ outgoing G z)
    (hf : Local (outgoing G z) i f) (j : ℕ) (x : Point) :
    avg G.weight f / 2 ≤
      avg G.weight (fun π => f π * shareOf (mass G j x) (cap b m j) π i) + debt G j x z := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr G.pos
  have hc : 1/(2*((outgoing G z).card:ℝ)) ≤ charge m :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (out_card hz) (by norm_num))
  have hl (l : Slot m) :
      avg G.weight f/2 - charge m ≤ avg G.weight (fun π => f π * hit π i (G.label z l)) :=
    (sub_le_sub_left hc _).trans
      (local_half G.unit G.uniform (out_level G z) hi (label_out hz l) hf)
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun l _ => hl l)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,slot_card,
    ← avg_sum _ _ (fun l π => f π * hit π i (G.label z l))] at hs
  push_cast at hs
  have ht := G.unit.mono (fun π =>
    (mul_le_mul_of_nonneg_left (hit_err G j x z π i) (hf.nn π)).trans
      (mul_le_of_le_one_left (deficit_nn G j x z π) (hf.le π)))
  simp only [mul_sub,Finset.mul_sum,mul_left_comm (f _) (32*(m:ℝ)),avg_sub,avg_left] at ht
  unfold debt
  rw [← sub_le_iff_le_add',← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [ht,hs]

end Bulk.Net.Mosaic
