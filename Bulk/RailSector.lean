module

public import Bulk.RailShift

/-! # An identity inside a fixed divergence sector -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rail
open Wire Classical Finset Bulk.Cubic Choice
open Route (Way Paint)
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k M : ℕ} [NeZero k]
    {m : Mask k} {π σ τ : Perm ι} {c : ι → Paint} {a b : ι → Bool}
    {u v : Coins k M} {i j : ι} {r p : ℝ}
variable {D : Board ι k} {z : Space} {A : Reading D z}
    {κ : Kept m M ↪ ι} {w : ι → Way → Bool → ℝ}


lemma Pick.average_eq (h : Pick D π c κ) (A : Reading D z) (a : ι → Bool)
    (he : divergence (current m v) = divergence (current m u)) (f : ℝ → ℝ≥0∞) :
    average D π c (write κ a v) (fun σ => f (reading A σ)) =
    average D π c (write κ a u) (fun σ => f
      (reading A σ + (Phase.flux z (current m v) - Phase.flux z (current m u)))) := by
  obtain ⟨ρ,hr⟩ := exists_perm_of_divergence_eq he
  have him : (fiber D π c (write κ a u)).image (renew κ ρ) = fiber D π c (write κ a v) := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun _ hs => h.transfer hr hs) ?_
    rw [card_image_of_injective _ (renew_inj ..),h.size a hr]
  rw [average,average,h.size a hr]
  congr 1
  rw [← him,sum_image (renew_inj ..).injOn]
  refine sum_congr rfl fun σ hσ => congrArg f ?_
  linarith only [h.shift A hr hσ]

omit [NeZero k] in
lemma sum_average (D : Board ι k) (π : Perm ι) (c : ι → Paint) (a : ι → Bool)
    {U : Type} (S : Finset U) (F : U → Perm ι → ℝ≥0∞) :
    ∑ i ∈ S, average D π c a (F i) =
      average D π c a (fun σ => ∑ i ∈ S, F i σ) := by
  simp only [average,← mul_sum]
  exact congrArg (_ * ·) sum_comm

omit [NeZero k] in
lemma min_average (D : Board ι k) (π : Perm ι) (c : ι → Paint) (a : ι → Bool)
    (h : Allow D π c a) (K : ℝ≥0∞) (F : Perm ι → ℝ≥0∞)
    (he : ∀ σ, K ≤ F σ) : K ≤ average D π c a F := by
  have hp := card_pos.mpr (show (fiber D π c a).Nonempty from ⟨π,own h⟩)
  refine le_trans ?_ (mul_le_mul_right (sum_le_sum (s:=fiber D π c a) fun σ _ => he σ) _)
  rw [sum_const,nsmul_eq_mul,← mul_assoc,ENNReal.inv_mul_cancel (by positivity)
    (ENNReal.natCast_ne_top _),one_mul]

end Bulk.Rail
