module

public import Gas.TagSorted

/-! # Count labels in cycles of a given length before and after removing one -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Empirical

open MeasureTheory Finset BoseGas2D.Gas
open BoseGas2D.Gas.Tag (sector sector_map relabel card_block)
open scoped ENNReal Nat
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {k : ℕ}

def count (k : ℕ) (π : Perm ι) : ℝ := ∑ a, if (orbit π a).card = k then 1 else 0

lemma count_nn (k : ℕ) (π : Perm ι) : 0 ≤ count k π :=
  sum_nonneg fun _ _ => by split <;> norm_num

lemma count_map (e : ι ≃ κ) (π : Perm ι) (k : ℕ) : count k (e.permCongr π) = count k π := by
  unfold count
  rw [← Equiv.sum_comp e]
  simp only [relabel,card_map]

lemma count_add [NeZero k] (σ : Perm ι) :
    count k (sumCongr (finRotate k) σ) = k + count k σ := by
  have he (i : ι) : (orbit (sumCongr (finRotate k) σ) (Sum.inr i)).card =
      (orbit σ i).card := by
    have h := BoseGas2D.Gas.Tag.mapped (π:=σ) (σ:=sumCongr (finRotate k) σ)
      Function.Embedding.inr (fun _ => rfl) i
    exact (congrArg Finset.card h).trans (card_map _)
  unfold count
  rw [Fintype.sum_sum_type]
  simp only [card_block,he,↓reduceIte,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

lemma count_sort {S : Type*} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν] (M : S → S → ℝ≥0∞)
    (E : S → S → ℝ) {n i : ℕ} (hi : i ≤ n) (f : ℝ → ℝ≥0∞) :
    (((n+1)! : ℝ≥0∞)⁻¹ * ∑ π : Perm (Fin (n+1)),
      ENNReal.ofReal (count (i+1) π) * f (count (i+1) π) * sector ν M E π) =
    ((n-i)! : ℝ≥0∞)⁻¹ * ∑ σ : Perm (Fin (n-i)),
      f (((i+1:ℕ):ℝ) + count (i+1) σ) * sector ν M E (sumCongr (finRotate (i+1)) σ) := by
  let F := fun (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι) (π : Perm ι) =>
    if (orbit π a).card = i+1 then f (count (i+1) π) * sector ν M E π else 0
  have hf : ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (e : ι ≃ κ) (a : ι) (π : Perm ι), F κ (e a) (e.permCongr π) = F ι a π := by
    intro ι κ _ _ _ _ e a π
    unfold F
    rw [relabel,card_map,count_map,sector_map]
  have ha := BoseGas2D.Gas.Tag.sort F hf n
  rw [sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi))] at ha
  · refine Eq.trans ?_ (ha.trans ?_)
    · have hm (π : Perm (Fin (n+1))) :
          ENNReal.ofReal (count (i+1) π) * f (count (i+1) π) * sector ν M E π =
            ∑ a, F _ a π := by
        have hn (a : Fin (n+1)) : 0 ≤ (if (orbit π a).card = i+1 then (1:ℝ) else 0) := by
          split <;> norm_num
        rw [count, ENNReal.ofReal_sum_of_nonneg (fun a _ => hn a),sum_mul,sum_mul]
        refine sum_congr rfl fun a _ => ?_
        unfold F
        split <;> simp [count]
      have hu (a : Fin (n+1)) : ∑ π, F _ a π = ∑ π, F (Fin (n+1)) 0 π := by
        rw [← Equiv.sum_comp (Equiv.swap 0 a).permCongr]
        exact sum_congr rfl fun π _ => by simpa using hf _ _ (Equiv.swap 0 a) 0 π
      simp_rw [hm]
      rw [sum_comm]
      simp_rw [hu]
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm]
    · simp only [F,card_block,↓reduceIte,count_add]
  · intro j _ hj
    simp [F,card_block,hj]

end Bulk.Empirical
