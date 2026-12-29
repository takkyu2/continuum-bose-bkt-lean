module

public import Bulk.OrderGap

/-! # Comparing ranks after inserting one distinguished atom -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}

variable {w : ι → ℝ} {f : V → ℝ} {S : Finset ι}

lemma rank_strict (hw : ∀ i, w i ≤ x) (hj : j < S.card) (hb : ∀ i ∈ S, b < w i) :
    b < rank w j := by
  obtain ⟨i,hi,ht⟩ := exists_min_image S w (card_pos.mp ((Nat.zero_le _).trans_lt hj))
  exact (hb i hi).trans_le (rank_ge hw hj ht)

lemma sorted_eq {w : ℕ → ℝ} (hw : Profile w) (ha : Antitone w) : rank w = w := by
  funext j
  refine le_antisymm (rank_le (hw.nn j) ?_)
    (rank_ge hw.bound (S:=range (j+1)) (by simp)
      fun i hi => ha (Nat.le_of_lt_succ (mem_range.mp hi)))
  intro b hb S hj hh
  by_contra! he
  have hs : S ⊆ range j := by
    intro i hi
    exact mem_range.mpr (lt_of_not_ge fun h => he.not_ge ((hh i hi).trans (ha h)))
  exact hj.not_ge ((card_le_card hs).trans_eq (card_range j))

lemma sorted_twice (hw : Profile w) : rank (rank w) = rank w :=
  sorted_eq hw.sorted (decreasing hw.bound)

lemma rank_scaled (hw : Profile w) (hc : 0 ≤ c) (j : ℕ) :
    rank (fun i => c*w i) j = c * rank w j := by
  have h1 : ∀ i, c*w i ≤ c := fun i => mul_le_of_le_one_right hc (hw.bound i)
  have h2 := rank_nn (w:=fun i => c*w i) h1 j
  refine le_antisymm (rank_le (mul_nonneg hc (hw.sorted.nn _)) ?_) ?_
  · intro b hb S hj hs
    by_cases hp : 0 < c
    · exact (div_le_iff₀' hp).mp (rank_ge hw.bound hj fun i hi => (div_le_iff₀' hp).mpr (hs i hi))
    obtain ⟨i,hi⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hj)
    exact False.elim (hp (hb.trans_le ((hs i hi).trans (h1 i))))
  rcases hc.eq_or_lt with h|hp
  · subst c;rw [zero_mul];exact h2
  rw [← le_div_iff₀' hp]
  refine rank_le (div_nonneg h2 hc) fun b _ S hj hs => ?_
  exact (le_div_iff₀' hp).mpr (rank_ge h1 hj fun i hi => mul_le_mul_of_nonneg_left (hs i hi) hc)

def skip (i : ι) (w : ι → ℝ) (l : ι) := if l = i then 0 else w l

lemma skip_le (hw : Profile w) (i l : ι) : skip i w l ≤ w l := by
  unfold skip;split
  · exact hw.nn _
  exact le_rfl

lemma rank_insert (hw : Profile w) (hf : Profile f) (i : ι) (a : V)
    (h1 : w i ≤ f a) (h2 : ∀ j, rank (skip i w) j ≤ rank (skip a f) j) (j : ℕ) :
    rank w j ≤ rank f j := by
  have hbound (l) := (skip_le hw i l).trans (hw.bound l)
  have hmono := rank_mono (skip_le hf a) hf.bound
  by_contra! hn
  have hn' := hf.sorted.nn j
  obtain ⟨S,hj,hs⟩ := rank_witness hn' hn
  have he (l) (hl : l ∈ S) (hne : l ≠ i) : rank f j < skip i w l := by
    rw [skip,ite_eq_right hne];exact hs l hl
  by_cases hi : i ∈ S
  · have ha := (hs i hi).trans_le h1
    cases j with
    | zero =>
      exact ha.not_ge (rank_ge hf.bound (S:={a}) (by simp) (by simp))
    | succ j =>
      have hj' : j < (S.erase i).card := by rw [card_erase_of_mem hi];omega
      have h := (rank_strict hbound hj' fun l hl =>
        he l (mem_of_mem_erase hl) (mem_erase.mp hl).1).trans_le (h2 j)
      obtain ⟨R,hR,hr⟩ := rank_witness hn' h
      have hna : a ∉ R := fun h' => (hr a h').not_ge (by simpa [skip] using hn')
      apply (lt_irrefl (rank f (j+1)))
      refine rank_strict hf.bound (S:=insert a R) (by rw [card_insert_of_notMem hna];omega) ?_
      intro l hl
      rcases mem_insert.mp hl with rfl|hl
      · exact ha
      exact (hr l hl).trans_le (skip_le hf _ _)
  exact (rank_strict hbound hj fun l hl => he l hl (fun e => hi (e ▸ hl))).not_ge
    ((h2 j).trans (hmono j))

end Bulk.PD
