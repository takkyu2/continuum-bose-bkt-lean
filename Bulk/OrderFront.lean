module

public import Bulk.OrderInsert

/-! # Splitting off one atom and rescaling the remainder of the sequence -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}

variable {w : ι → ℝ} {f : V → ℝ}

lemma restrict_rank (hw : ∀ i, w i ≤ x) (e : V ↪ ι)
    (he : ∀ i, 0 < w i → ∃ j, e j = i) : rank w = rank (w ∘ e) := by
  funext j
  have h : ∀ i, (w ∘ e) i ≤ x := fun i => hw _
  apply le_antisymm
  · refine rank_le (rank_nn h j) fun b hb S hj hs => ?_
    have hx (i : S) := he i (hb.trans_le (hs i i.2))
    choose d hd using hx
    have hinj : Injective d := by
      intro i k hik
      exact Subtype.ext ((hd i).symm.trans ((congrArg e hik).trans (hd k)))
    refine rank_ge h (S:=univ.image d)
      (by rwa [card_image_of_injective _ hinj,card_univ,Fintype.card_coe]) ?_
    intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    rw [comp_apply,hd]
    exact hs i i.2
  exact inject_le hw (fun _ _ _ hs => ⟨e,e.injective.injOn,hs⟩) j

lemma peel (hw : Profile w) (hf : Profile f) (i : ι) (e : V ↪ ι)
    (hc : 0 ≤ c) (he : ∀ j, e j ≠ i) (hm : ∀ j, w (e j) = c * f j)
    (hu : ∀ k, 0 < w k → k ≠ i → ∃ j, e j = k) (j : ℕ) :
    rank (skip i w) j = c * rank f j := by
  have h0 (k) (hk : 0 < skip i w k) : ∃ l, e l = k := by
    apply hu k (hk.trans_le (skip_le hw _ _))
    exact fun h => hk.not_ge (by simp [skip,h])
  have hs : skip i w ∘ e = fun j => c * f j := by
    funext l;rw [comp_apply,skip,ite_eq_right (he l),hm]
  rw [restrict_rank (fun k => (skip_le hw i k).trans (hw.bound k)) e h0,hs,rank_scaled hf hc]

def front (a : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => a
  | n+1 => (1-a) * x n

lemma front_sum {x : ℕ → ℝ} (hx : Profile x) (a : ℝ) :
    HasSum (front a x) (a + (1-a) * ∑' i, x i) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [sum_range_one,front,add_sub_cancel_left]
  exact hx.sums.hasSum.mul_left _

lemma Profile.front_valid {x : ℕ → ℝ} (hx : Profile x) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    Profile (front a x) := by
  refine ⟨?_,(front_sum hx a).summable,(front_sum hx a).tsum_eq.trans_le ?_⟩
  · rintro (_|i)
    · exact ha.1
    exact mul_nonneg (sub_nonneg.mpr ha.2) (hx.nn i)
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr ha.2) hx.mass]

lemma rank_front {x : ℕ → ℝ} (hx : Profile x) (ha : a ∈ Set.Icc (0:ℝ) 1) (j : ℕ) :
    rank (skip 0 (front a x)) j = (1-a) * rank x j := by
  let e : ℕ ↪ ℕ := ⟨Nat.succ,Nat.succ_injective⟩
  refine peel (hx.front_valid ha) hx _ e (sub_nonneg.mpr ha.2) (fun i => Nat.succ_ne_zero i)
    (fun _ => rfl) ?_ j
  rintro (_|k) _ h
  · exact False.elim (h rfl)
  exact ⟨k,rfl⟩

lemma prepend (hw : Profile w) (hf : Profile f) (i : ι) (e : V ↪ ι)
    (he : ∀ j, e j ≠ i) (hm : ∀ j, w (e j) = (1-w i) * f j)
    (hu : ∀ k, 0 < w k → k ≠ i → ∃ j, e j = k) :
    rank w = rank (front (w i) (rank f)) := by
  have hi : w i ∈ Set.Icc (0:ℝ) 1 := ⟨hw.nn i,hw.bound i⟩
  have h1 := hf.sorted.front_valid hi
  have h2 (j : ℕ) : rank (skip i w) j = rank (skip 0 (front (w i) (rank f))) j := by
    rw [rank_front hf.sorted hi,sorted_twice hf,peel hw hf _ e (sub_nonneg.mpr hi.2) he hm hu]
  funext j
  exact le_antisymm (rank_insert hw h1 i 0 le_rfl (fun k => (h2 k).le) j)
    (rank_insert h1 hw 0 i le_rfl (fun k => (h2 k).ge) j)

end Bulk.PD
