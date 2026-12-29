module

public import Bulk.HelicityNormal

/-! # Bounding the first zero lower response and last positive upper response -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.NearIdeal
open MeasureTheory
open scoped ENNReal Nat
open Filter Topology
variable {v : Space → ℝ≥0∞} {L T ρ ε Δ d D a c : ℝ} {n N : ℕ}



def lowerSet (v : Space → ℝ≥0∞) (ρ : ℝ) := {T : ℝ | 0 < T ∧ lowerHelicity v ρ T = 0}
def upperSet (v : Space → ℝ≥0∞) (ρ : ℝ) := {T : ℝ | 0 < T ∧ 0 < upperHelicity v ρ T}

lemma between (hv : IsRepulsive v) (hρ : 0 < ρ) {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hc : ∀ T, 0 < T → T ≤ A → 0 < lowerHelicity v ρ T)
    (hh : ∀ T, B ≤ T → lowerHelicity v ρ T = 0 ∧ upperHelicity v ρ T = 0) :
    (lowerSet v ρ).Nonempty ∧ (upperSet v ρ).Nonempty ∧
    BddBelow (lowerSet v ρ) ∧ BddAbove (upperSet v ρ) ∧
    A ≤ lowerBoundary v ρ ∧ lowerBoundary v ρ ≤ upperBoundary v ρ ∧ upperBoundary v ρ ≤ B := by
  have hL : B ∈ lowerSet v ρ := ⟨hb,(hh B le_rfl).1⟩
  have hU : A ∈ upperSet v ρ := ⟨ha,(hc A ha le_rfl).trans_le (envelopes hv hρ ha).2.1⟩
  have hl : ∀ t ∈ lowerSet v ρ, A ≤ t := by
    rintro t ⟨ht,ht'⟩
    exact le_of_not_gt fun h => (hc t ht h.le).ne' ht'
  have hu : ∀ t ∈ upperSet v ρ, t ≤ B := by
    rintro t ⟨_,ht⟩
    exact le_of_not_gt fun h => ht.ne' (hh t h.le).2
  have bl : BddBelow (lowerSet v ρ) := ⟨A,hl⟩
  have bu : BddAbove (upperSet v ρ) := ⟨B,hu⟩
  refine ⟨⟨B,hL⟩,⟨A,hU⟩,bl,bu,le_csInf ⟨B,hL⟩ hl,?_,csSup_le ⟨A,hU⟩ hu⟩
  by_contra! he
  obtain ⟨t,ht,ht'⟩ := exists_between he
  have hT : 0 < t := (ha.trans_le (le_csSup bu hU)).trans ht
  obtain ⟨h₀,h₁,_⟩ := envelopes hv hρ hT
  rcases h₀.eq_or_lt with h|h
  · exact ht'.not_ge (csInf_le bl (show t ∈ lowerSet v ρ from ⟨hT,h.symm⟩))
  exact ht.not_ge (le_csSup bu (show t ∈ upperSet v ρ from ⟨hT,h.trans_le h₁⟩))

lemma squeeze (hv : IsRepulsive v) (hi : 0 < strength v)
    (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, (lowerSet v ρ).Nonempty ∧ (upperSet v ρ).Nonempty ∧
      BddBelow (lowerSet v ρ) ∧ BddAbove (upperSet v ρ) ∧
      (1-ε)*idealTemperature ρ ≤ lowerBoundary v ρ ∧
      lowerBoundary v ρ ≤ upperBoundary v ρ ∧ upperBoundary v ρ ≤ (1+ε)*idealTemperature ρ := by
  obtain ⟨d₁,c,h₁,hc,hl⟩ := positive hv hi he he'
  obtain ⟨d₂,h₂,hh⟩ := normal hv hi he
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds h₁),
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds h₂)] with ρ hρ h₁' h₂'
  have hρ' : 0 < ρ := hρ
  have ht := ideal_pos hρ'
  exact between hv hρ' (mul_pos (sub_pos.mpr he') ht) (by positivity)
    (fun T hT h => (mul_pos hc hρ').trans_le (hl ρ T hρ' h₁' hT h)) (hh ρ · hρ' h₂')

end Bulk.NearIdeal
