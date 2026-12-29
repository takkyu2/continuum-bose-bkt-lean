module

public import Bulk.CutAbstract

/-! # Select a measurable invariant prediction from a countable family -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Classical
open scoped ENNReal
open Bulk.Cut

variable {E G : Type} [MeasurableSpace E] [Group G] [Countable G]
  {act : G → E → E} {μ ν : Measure E} {c : ℝ≥0∞} {K R : E → E → ℝ≥0∞}

lemma choice_sum {X : Type} [Nonempty X] (r f : X → ℝ≥0∞) (hr : ∑' g, r g ≠ ⊤) :
    ∃ g, f g * ∑' i, r i ≤ ∑' i, r i * f i := by
  by_cases h : ∀ i, r i = 0
  · exact ⟨Classical.arbitrary _,by simp [h]⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  by_contra! hc
  let s := ∑' j, r j * f j
  have hs : s ≠ ⊤ := ne_of_lt (lt_of_lt_of_le (hc i) le_top)
  have hh (j : X) : r j*s ≤ r j*(f j*∑' i, r i) := mul_le_mul_right (hc j).le _
  have hu := ENNReal.tsum_lt_tsum (f:=fun j => r j*s) (by rw [ENNReal.tsum_mul_right];exact ENNReal.mul_ne_top hr hs)
    hh (ENNReal.mul_lt_mul_right hi (ne_top_of_le_ne_top hr (ENNReal.le_tsum i)) (hc i))
  simp_rw [← mul_assoc,ENNReal.tsum_mul_right] at hu
  change (∑' j, r j) * s < s * ∑' j, r j at hu
  rw [mul_comm s] at hu
  exact lt_irrefl _ hu

lemma measurable_first {I : Type} [Countable I] [Nonempty I]
    (q : I → E → ℝ) (P : I → E → Prop)
    (hq : ∀ i, Measurable (q i)) (hp : ∀ i, MeasurableSet {x | P i x})
    (iq : ∀ i g x, q i (act g x) = q i x) (ip : ∀ i g x, P i (act g x) ↔ P i x)
    (h : ∀ x, ∃ i, P i x) :
    ∃ Q : E → ℝ, Measurable Q ∧ (∀ g x, Q (act g x) = Q x) ∧
      ∀ x, ∃ i, P i x ∧ Q x = q i x := by
  obtain ⟨a,ha⟩ := exists_surjective_nat I
  have hv (x : E) : ∃ n, P (a n) x := by
    obtain ⟨i,hi⟩ := h x
    obtain ⟨n,rfl⟩ := ha i
    exact ⟨n,hi⟩
  refine ⟨fun x => q (a (Nat.find (hv x))) x,Measurable.find
    (f:=fun n => q (a n)) (p:=fun n => P (a n)) (fun n => hq _) (fun n => hp _) hv,?_,
      fun x => ⟨_,Nat.find_spec (hv x),rfl⟩⟩
  intro g x
  dsimp only
  rw [iq]
  have he : Nat.find (hv (act g x)) = Nat.find (hv x) :=
    Nat.find_congr (Nat.find_spec (hv (act g x))) fun _ _ => ip _ _ _
  rw [he]

end Bulk.RelayShift
