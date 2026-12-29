module

public import Bulk.SpurCompare

/-! # The weighted sum of successful exchanges -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Spur
open Bulk.Rail
open Wire Classical Finset Bulk.Cubic Choice
open Route (Way Paint)
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k M : ℕ} [NeZero k]
    {m : Mask k} {π σ τ : Perm ι} {c : ι → Paint} {a b : ι → Bool}
    {u v : Coins k M} {i j : ι} {r p : ℝ}
variable {D : Board ι k} {z : Space} {A : Reading D z}
    {κ : Kept m M ↪ ι} {w : ι → Way → Bool → ℝ}
variable {x y : Vertex k} {s : ℝ}


def bill (D : Board ι k) (r : ℝ) (x y : Vertex k) :=
  ∑ c, ∑ a, ∑ π, mass D r π c a * ENNReal.ofReal (wins D π c a x y)

lemma collect (h : Bounded D r) (hne : x ≠ y) (hs : 0 < s) (M : ℕ) :
    (∑ π, total D π * ENNReal.ofReal (Rail.bits D r π M (gain M s x y))) ≤
      bill D r x y + bill D r y x := by
  have done : (∑ π, ∑ c, ∑ a, mass D r π c a * prize D π c x y a) =
      bill D r x y + bill D r y x := by
    rw [sum_comm]
    unfold bill
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    simp only [prize,mul_add,sum_add_distrib]
  rw [← done]
  refine sum_le_sum fun π _ => ?_
  have hh := h.law π
  rw [Rail.bits,avg,ENNReal.ofReal_sum_of_nonneg (fun c _ => mul_nonneg (hh.nn c) gain_nn),
    mul_sum]
  refine sum_le_sum fun c _ => ?_
  obtain ⟨κ,hκ⟩ := allocate D π c M
  rw [ENNReal.ofReal_mul (hh.nn c),← mul_assoc,← h.bits]
  exact weighted hκ hne hs r

lemma whole (h : Bounded D r) (π : Perm ι) :
    (∑ c, ∑ a, mass D r π c a) = total D π := by
  simp_rw [h.bits]
  rw [← mul_sum,← ENNReal.ofReal_sum_of_nonneg (fun c _ => (h.law π).nn c),
    (h.law π).prob,ENNReal.ofReal_one,mul_one]

lemma upper (h : Bounded D r) : bill D r x y ≤ ∑ π, total D π := by
  unfold bill
  rw [show (∑ π, total D π) = ∑ c, ∑ a, ∑ π, mass D r π c a by
    simp_rw [← whole h]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (mark_le _))

end Bulk.Spur
