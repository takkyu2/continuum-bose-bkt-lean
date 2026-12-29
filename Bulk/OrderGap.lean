module

public import Bulk.OrderSum

/-! # Sorting contracts the total absolute difference -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}

structure Profile (w : ι → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  sums : Summable w
  mass : ∑' i, w i ≤ 1

def gap (f g : ι → ℝ) := ∑' i, |f i-g i|

variable {w f g : ι → ℝ}

lemma Profile.bound (h : Profile w) (i : ι) : w i ≤ 1 :=
  (h.sums.le_tsum i (fun j _ => h.nn j)).trans h.mass

lemma Profile.sorted (h : Profile w) : Profile (rank w) :=
  ⟨rank_nn h.bound,(rank_sum h.nn h.sums).summable,(rank_sum h.nn h.sums).tsum_eq.trans_le h.mass⟩

lemma Profile.diff (hf : Profile f) (hg : Profile g) : Summable (fun i => |f i - g i|) :=
  (hf.sums.sub hg.sums).abs

lemma Profile.finite [Fintype ι] (h : ∀ i, 0 ≤ w i) (h' : ∑ i, w i ≤ 1) :
    Profile w := ⟨h,(hasSum_fintype w).summable,(tsum_fintype _).trans_le h'⟩

lemma gap_le (hf : Profile f) (hg : Profile g) : gap f g ≤ 2 := by
  have h (i : ι) : |f i - g i| ≤ f i + g i := by
    rw [abs_le]
    constructor <;> linarith [hf.nn i,hg.nn i]
  refine ((hf.diff hg).tsum_le_tsum h (hf.sums.add hg.sums)).trans ?_
  rw [hf.sums.tsum_add hg.sums]
  linarith [hf.mass,hg.mass]

lemma common (f g : ι → ℝ) (hf : Profile f) (hg : Profile g) :
    gap f g = (∑' i, f i) + (∑' i, g i) - 2 * ∑' i, min (f i) (g i) := by
  have hmin : Summable (fun i => min (f i) (g i)) :=
    .of_nonneg_of_le (fun i => le_min (hf.nn i) (hg.nn i)) (fun _ => min_le_left _ _) hf.sums
  have he : (fun i => |f i-g i|) = fun i => (f i + g i) - 2 * min (f i) (g i) := by
    funext i
    rcases le_total (f i) (g i) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)];ring
    rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)];ring
  unfold gap
  rw [he,(hf.sums.add hg.sums).tsum_sub (hmin.mul_left 2),hf.sums.tsum_add hg.sums,tsum_mul_left]

lemma contraction (hf : Profile f) (hg : Profile g) :
    gap (rank f) (rank g) ≤ gap f g := by
  let w := fun i => min (f i) (g i)
  have hw : ∀ i, 0 ≤ w i := fun i => le_min (hf.nn i) (hg.nn i)
  have hs : Summable w := .of_nonneg_of_le hw (fun _ => min_le_left _ _) hf.sums
  have hu : ∀ j, rank w j ≤ min (rank f j) (rank g j) :=
    fun j => le_min (rank_mono (fun _ => min_le_left _ _) hf.bound j)
      (rank_mono (fun _ => min_le_right _ _) hg.bound j)
  have ht : Summable (fun j => min (rank f j) (rank g j)) :=
    .of_nonneg_of_le (fun i => le_min (hf.sorted.nn i) (hg.sorted.nn i))
      (fun _ => min_le_left _ _) hf.sorted.sums
  rw [common _ _ hf.sorted hg.sorted,common _ _ hf hg,
    (rank_sum hf.nn hf.sums).tsum_eq,(rank_sum hg.nn hg.sums).tsum_eq]
  have h : (∑' i, w i) ≤ ∑' j, min (rank f j) (rank g j) :=
    (rank_sum hw hs).tsum_eq.ge.trans ((rank_sum hw hs).summable.tsum_le_tsum hu ht)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)) _

end Bulk.PD
