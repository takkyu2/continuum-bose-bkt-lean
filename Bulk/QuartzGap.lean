module

public import Bulk.QuartzLink
public import Bulk.QuartzArms

/-! # Payment for shortages under the unrestricted measure only -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Quartz
open MeasureTheory Set Classical Block Route Survive Turn Turn.Beacon Pinned
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D B : ℝ}
open Cut Limit
open scoped Nat


variable [NeZero X.N] {W : Mix n j} {E : Event}

lemma per_cut (hv : Measurable X.v)
    (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (W G))
    (h : Good X H j) (ha : 0 ≤ X.α) (hb : X.α ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (E : Event) (T : ℝ) (J : ℕ) (δ : ℝ) (A B : Place n) :
    links E X j T J A B * cutSum X W A B 1 (.flags ∅) * ENNReal.ofReal (Iris.face X.α δ n) ≤
      links E X j T J A B * cutSum X W A B 1 .count +
      restWeight X.v X.L T X.m J (j+1) B A *
        armsMean X.v X.L X.h X.m j A B (fun P Q => Iris.low X q δ P Q B) *
        ENNReal.ofReal (Iris.face X.α δ n) := by
  rw [cut_flags,cutFlags_empty h hv hw ha hb,mul_assoc]
  refine (mul_le_mul_right (arms hv h.step q δ j A B) _).trans ?_
  rw [mul_add,← mul_assoc (links _ _ _ _ _ _ _) _ (ENNReal.ofReal _)]
  exact add_le_add (mul_le_mul_right (cut_mean hv hw h hq hq' A B) _)
    (mul_le_mul_left (mul_le_mul_left (links_le E X j T J A B) _) _)

lemma flags_total (E : Event) (W : Mix n j) (T : ℝ) (J : ℕ) :
    ∑ π, ptrace E X W T J π ∅ = ∑ π, total E X W T J π (.flags ∅) := by
  unfold total
  simp_rw [cut_flags]
  rfl

lemma flags_one (W : Mix n j) (A B : Place n) (π : Perm (Fin n)) :
    cutSum X W A B π (.flags ∅) = cutSum X W A B 1 (.flags ∅) := by rw [cut_flags,cut_flags]

end Bulk.Quartz
