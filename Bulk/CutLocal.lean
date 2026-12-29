module

public import Bulk.CutJensen
public import Bulk.CutIntegral

/-! # The test for a single local split and its reverse operation -/

@[expose] public section
noncomputable section
open Equiv Finset
namespace Bulk.Half
open BoseGas2D.Gas (orbit)
open Classical

variable {ι V : Type} [Fintype ι] [DecidableEq ι] [DecidableEq V]
  {f : ℝ → ℝ} (v : ι → V) (π : Perm ι) (i j : ι)

def splitTest (f : ℝ → ℝ) (v : ι → V) (π : Perm ι) (i j : ι) :=
  if i ≠ j ∧ π.SameCycle i j then
    bias f (blockOf v i).card (localSet (blockOf v i) (π * swap i j) i).card else 0

lemma split_unit (hf : Probe f) :
    0 ≤ splitTest f v π i j ∧ splitTest f v π i j ≤ 1 := by
  unfold splitTest
  split
  · exact bias_unit hf _ _
  norm_num

lemma split_sum (S : Finset ι) (hi : i ∈ S) (g : ℕ → ℝ) :
    (∑ j ∈ S, if i ≠ j ∧ π.SameCycle i j then g (localSet S (π * swap i j) i).card else 0) =
      ∑ l ∈ Ico 1 (localSet S π i).card, g l := by
  rw [← sum_filter,← cut_lengths hi π]
  suffices S.filter (fun j => i ≠ j ∧ π.SameCycle i j) = (localSet S π i).erase i by rw [this]
  ext j
  simp only [mem_filter,mem_erase,local_mem]
  grind

lemma joined_sum (S : Finset ι) (hi : i ∈ S) (a : ℝ) :
    (∑ j ∈ S, if i ≠ j ∧ (π * swap i j).SameCycle i j then a else 0) =
      ((S.card:ℝ)-(localSet S π i).card)*a := by
  have he : S.filter (fun j => i ≠ j ∧ (π * swap i j).SameCycle i j) = S \ localSet S π i := by
    ext j
    simp only [mem_filter,mem_sdiff,local_mem]
    by_cases h : i = j
    · subst j
      simp [hi,show π.SameCycle i i from .rfl]
    rw [toggle _ h]
    tauto
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,card_sdiff_of_subset
    (show localSet S π i ⊆ S from inter_subset_left),Nat.cast_sub
      (card_le_card (show localSet S π i ⊆ S from inter_subset_left))]

omit [DecidableEq ι] in
lemma pick_weight (g : ι → ℝ) :
    (∑ j, pick v i j * g j) = (∑ j ∈ blockOf v i, g j)/(blockOf v i).card := by
  simp only [pick,blockOf,ite_mul,zero_mul,← sum_filter,← mul_sum,div_eq_inv_mul]

lemma one_probe (hf : Probe f) :
    f (localRatio v π i) + (∑ j, pick v i j * splitTest f v (π * swap i j) i j) ≤
      (∫ t in (0:ℝ)..1, f t) + pick v i i + ∑ j, pick v i j * splitTest f v π i j := by
  let S := blockOf v i
  let d := S.card
  let r := (localSet S π i).card
  have hi := in_block v i
  have hd : (0:ℝ) < d := by exact_mod_cast block_pos v i
  have hr : 1 ≤ r := card_pos.mpr ⟨i,local_mem.mpr ⟨hi,.rfl⟩⟩
  have hl : r ≤ d := card_le_card inter_subset_left
  rw [pick_weight,pick_weight]
  simp only [splitTest,mul_assoc,swap_mul_self,mul_one]
  rw [joined_sum π i _ hi,split_sum π i _ hi (bias f d)]
  have he : pick v i i = (d:ℝ)⁻¹ := by simp only [pick,ite_true]; rfl
  rw [he]
  change f (r/d) + ((d:ℝ)-r)*bias f d r /d ≤ _ + _ + (∑ l ∈ Ico 1 r, bias f d l)/d
  apply le_of_mul_le_mul_left _ hd
  rw [mul_add,mul_add,mul_add,mul_inv_cancel₀ hd.ne',mul_div_cancel₀ _ hd.ne',
    mul_div_cancel₀ _ hd.ne',bias_identity hr hl]
  exact add_le_add_left (hf.bound (show 0 < d from block_pos v i)) _

end Bulk.Half
