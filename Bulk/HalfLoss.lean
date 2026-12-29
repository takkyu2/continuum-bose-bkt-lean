module

public import Mathlib

/-! # A three-step exchange costs three one-coordinate deficits

All quantities can be integrated before cancellation. In particular, no division
by a possibly vanishing kernel and no subtraction of extended integrals is used.
-/

@[expose] public section
noncomputable section

namespace Bulk.Half

open scoped ENNReal

/-- Keep the first left factor as a cap while changing one coordinate.
The envelope M must dominate the three products indicated below. -/
lemma cap_step {a b c d M : ℝ≥0∞} (x : ℝ≥0∞)
    (hab : a*b ≤ M) (hcb : c*b ≤ M) (hcd : c*d ≤ M) :
    min x a * b + c*d ≤ min x c * d + M := by
  rcases le_total c x with h|h
  · rw [min_eq_right h,add_comm]
    exact add_le_add le_rfl ((mul_le_mul_left (min_le_right _ _) _).trans hab)
  rw [min_eq_left h]
  have hh := mul_le_mul_left (min_le_left x a) b
  rcases le_total b d with hb|hb
  · exact add_le_add (hh.trans (mul_le_mul_right hb _)) hcd
  obtain ⟨y,hy⟩ := exists_add_of_le h
  refine (add_le_add hh le_rfl).trans (le_trans ?_ (add_le_add le_rfl hcb))
  rw [hy,add_mul,add_mul]
  calc
    _ = x*d + (x*b + y*d) := by ac_rfl
    _ ≤ _ := add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right hb _))

variable {S I : Type*} {A B : S → ℝ≥0∞} {M : I → S → ℝ≥0∞}

/-- Each cost is evaluated at the arriving configuration. -/
def Covers (A B : S → ℝ≥0∞) (M : I → S → ℝ≥0∞) (i : I) (x y : S) : Prop :=
  A x * B x ≤ M i y ∧ A y * B x ≤ M i y ∧ A y * B y ≤ M i y

lemma exchange {i j : I} {p q r s : S}
    (h : Covers A B M i p q) (k : Covers A B M j q r) (l : Covers A B M i r s) :
    A p * B p + A q * B q + A r * B r + A s * B s ≤
      A p * B s + M i q + M j r + M i s := by
  have u := cap_step (A p) h.1 h.2.1 h.2.2
  have v := cap_step (A p) k.1 k.2.1 k.2.2
  have w := cap_step (A p) l.1 l.2.1 l.2.2
  rw [min_self] at u
  calc
    _ ≤ min (A p) (A q) * B q + M i q + A r * B r + A s * B s :=
      add_le_add (add_le_add u le_rfl) le_rfl
    _ = min (A p) (A q) * B q + A r * B r + M i q + A s * B s := by ac_rfl
    _ ≤ min (A p) (A r) * B r + M j r + M i q + A s * B s :=
      add_le_add (add_le_add v le_rfl) le_rfl
    _ = min (A p) (A r) * B r + A s * B s + M i q + M j r := by ac_rfl
    _ ≤ min (A p) (A s) * B s + M i s + M i q + M j r :=
      add_le_add (add_le_add w le_rfl) le_rfl
    _ = min (A p) (A s) * B s + M i q + M j r + M i s := by ac_rfl
    _ ≤ _ := by gcongr; exact min_le_left _ _

end Bulk.Half
