module

public import Bulk.ScanFee

/-! # Splitting conflict loads into two ordered tests -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric

variable {f : Fee L r} {W : Fin n → Arm r} {x : Box k} {i : Fin n}

theorem either_order (hi : i ∈ failed f A W x) :
    flagged f (Finset.Iio i) W x (W i 0) (W i (Fin.last r)) A 1 ∨
    flagged f (Finset.Iio i.rev) (W ∘ Fin.revPerm) x (W i 0) (W i (Fin.last r)) A 1 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := (mem_filter.mp hi).2
  let S := observers L x W (univ.erase i)
  let S₁ := observers L x W (Finset.Iio i)
  let S₂ := observers L x W (Finset.Ioi i)
  let S₃ := observers L x (W ∘ Fin.revPerm) (Finset.Iio i.rev)
  have he (l : Fin n) : l ∈ S₂ ↔ Fin.revPerm l ∈ S₃ := by
    simp [S₂,S₃,observers]
  have hsmall (T : Finset (Fin n)) (ht : T ⊆ S) : (T.card:ℝ) ≤ A :=
    (Nat.cast_le.mpr (Finset.card_le_card ht)).trans h₂
  have h₄ : (S₁.card : ℝ) ≤ A := hsmall _ (by
    intro l hl
    simp [S,S₁,observers] at hl ⊢
    exact ⟨hl.1.ne,hl.2⟩)
  have h₅ : (S₃.card : ℝ) ≤ A := by
    rw [← Finset.card_equiv Fin.revPerm he]
    exact hsmall _ (by
      intro l hl
      simp [S,S₂,observers] at hl ⊢
      exact ⟨hl.1.ne',hl.2⟩)
  let e (l : Fin n) := f.cost (W l) (W i 0) (W i (Fin.last r))
  by_cases hb : 1 ≤ ∑ l ∈ S₁, e l
  · exact .inl ⟨h₀,h₁,h₄,hb⟩
  refine .inr ⟨h₀,h₁,h₅,?_⟩
  rw [← Finset.sum_equiv Fin.revPerm he (f:=e) (fun _ _ => by simp [e])]
  by_contra hh
  have hdis : Disjoint S₁ S₂ := by
    refine Finset.disjoint_left.mpr ?_
    simp only [S₁,S₂,observers,mem_filter,Finset.mem_Iio,Finset.mem_Ioi]
    exact fun _ h h' => (not_lt_of_ge h.1.le) h'.1
  have heq : S = S₁ ∪ S₂ := by
    ext l
    simp only [S,S₁,S₂,observers,mem_filter,mem_erase,Finset.mem_univ,and_true,Finset.mem_union,
      Finset.mem_Iio,Finset.mem_Ioi]
    rw [ne_iff_lt_or_gt]
    tauto
  change 2 ≤ ∑ l ∈ S, e l at h₃
  rw [heq,Finset.sum_union hdis] at h₃
  exact (not_lt_of_ge h₃) (by simpa [one_add_one_eq_two] using ENNReal.add_lt_add (lt_of_not_ge hb) (lt_of_not_ge hh))

theorem either_score {U : Finset (Box k)} (hx : x ∈ U) (hi : i ∈ failed f A W x) :
    1 ≤ takeEnds (alert f U A) i W (W i) +
      takeEnds (alert f U A) i.rev (W ∘ Fin.revPerm) (W i) := by
  have h₁ := nonneg f U A i W (W i 0) (W i (Fin.last r))
  have h₂ := nonneg f U A i.rev (W ∘ Fin.revPerm) (W i 0) (W i (Fin.last r))
  unfold takeEnds
  rcases either_order hi with hh | hh
  · refine le_add_of_le_of_nonneg ?_ h₂
    unfold alert;rw [ite_eq_left ⟨x,hx,hh⟩]
  · refine le_add_of_nonneg_of_le h₁ ?_
    unfold alert;rw [ite_eq_left ⟨x,hx,hh⟩]

end Bulk.Scan
