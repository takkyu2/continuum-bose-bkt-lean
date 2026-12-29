module

public import Bulk.RotorPanel

/-! # All translated binomial averages of the coded test are large -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift
variable {X : Type} {z : Space} {S : Finset Wind} {n : ℕ} {H : ℝ}
variable (P : Panel X z S n H)

namespace Panel

lemma enough (hz : Function.Injective (code z)) {x : X} (hx : P.live x) (w : Wind) :
    P.field x (P.home x + code z w) ≤ P.cost (P.spot x w) := by
  by_cases hw : w ∈ S
  · rw [P.record hz hx (⟨w,hw⟩:S)]
    exact approx_lo _ _
  have hh : ¬P.active (P.spot x w) := by
    rintro ⟨⟨y,v⟩,_,hv⟩
    exact hw ((P.tag.inj hz hv).2 ▸ v.property)
  have h₀ : P.spot x w ≠ 0 := P.tag.off (P.index x) w
  rw [cost,dite_eq_right hh,ite_eq_right h₀]
  exact (P.cap _ _).trans (by linarith)

lemma cost_floor (hz : Function.Injective (code z)) {u : ℕ} (hu : 1 ≤ u)
    (hf : ∀ x, P.live x → ∀ a, 1 ≤ fan z u (P.field x) a) (t : ℝ) :
    1 ≤ fan z u P.cost t := by
  by_cases he : ∃ x, P.live x ∧ ∃ v, P.spot x v = t
  · obtain ⟨x,hx,v,rfl⟩ := he
    exact (hf _ hx _).trans (fan_shift (P.enough hz hx) u v)
  refine (blank_fan hz hu t).trans (fan_at (z:=z) ?_ u)
  intro w
  have hn : ¬P.active (t + code z w) := by
    rintro ⟨⟨x,v⟩,hx,hv⟩
    refine he ⟨x,hx,v.val-w,?_⟩
    change P.spot x v = t + code z w at hv
    unfold spot at hv ⊢
    rw [code_sub];linarith only [hv]
  have := P.pos
  rw [blank,cost,dite_eq_right hn]
  split <;> linarith

end Panel

end Bulk.Roll
