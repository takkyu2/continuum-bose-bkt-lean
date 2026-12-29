module

public import Bulk.RibbonHot
public import Bulk.RibbonCold

/-! # One dilute bound simultaneously for every positive temperature -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

open Half
open scoped ENNReal

lemma all_temperatures {ε : ℝ} (he : 0 < ε) : Enclosed ε Set.univ := by
  obtain ⟨b,hb⟩ := cold_window he
  apply ((hot_window he).union ((middle_window he (half_pos critical_pos) b).union hb)).mono
  intro x _
  rcases le_total x (critical/2) with h|h
  · exact .inl h
  rcases le_total x b with g|g
  · exact .inr (.inl ⟨h,g⟩)
  exact .inr (.inr g)

def fraction (n : ℕ) (L T : ℝ) := max 0 (1 - critical * (Real.sqrt T*L)^3 / ((n+1:ℕ):ℝ))

lemma escaped_eq {n : ℕ} {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    escapedPart (ratio n L T) = fraction n L T := by
  have hp := ratio_pos hL hT n
  have ht : critical * (Real.sqrt T*L)^3 / ((n+1:ℕ):ℝ) = critical / ratio n L T :=
    (div_div_eq_mul_div critical _ _).symm
  rw [escapedPart,fraction,ht]
  rcases le_total (ratio n L T) critical with h|h
  · rw [min_eq_left h,div_self hp.ne',sub_self,max_eq_left
      (sub_nonpos.mpr ((one_le_div hp).mpr h))]
  rw [min_eq_right h,max_eq_right (sub_nonneg.mpr ((div_le_one hp).mpr h))]

theorem envelope {ε : ℝ} (he : 0 < ε) :
    ∃ δ K : ℝ, 0 < δ ∧ 2 ≤ K ∧ ∀ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ),
    IsRepulsive v → 0 < L → 0 < T → ((n+1:ℕ):ℝ)/L^3 * strength v ^ 3 ≤ δ →
    K ≤ ((n+1:ℕ):ℝ) →
    let r := max 0 (1 - critical * (Real.sqrt T*L)^3 / ((n+1:ℕ):ℝ))
    ∀ f : ℝ → ℝ, f 0 = 0 →
      (∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → 0 ≤ f y - f x ∧ f y - f x ≤ y-x) →
      ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t) →
      tagMean v L T n (fun k => f (k/((n+1:ℕ):ℝ))) ≤ (∫ t in (0:ℝ)..r, f t) + ε := by
  obtain ⟨δ,K,hδ,_,h⟩ := all_temperatures he
  refine ⟨δ,max 2 K,hδ,le_max_left _ _,?_⟩
  intro v L T n hv hl ht hi hn r f h₁ h₂ h₃
  have hb := h v L T n hv hl ht hi ((max_le_iff.mp hn).2) (Set.mem_univ _) f
    ⟨h₁,fun {x y} => h₂ x y⟩ h₃
  rw [escaped_eq hl ht] at hb
  exact hb

end Bulk.Ribbon
