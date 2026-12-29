module

public import Bulk.SurgeLevels

/-! # Exponential cost for destroying macroscopic connectivity -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surge

open Block Wire Route Classical
open scoped ENNReal

variable {S T U : Finset Point} {b k i j l m t : ℕ} {x : Point}
    {p q c d : ℝ} {f g : (Point → Prop) → ℝ}

def ruin (b t : ℕ) (X : Point → Prop) := mark (¬clear b t (chosen b X))

def bill (b t : ℕ) := ((Finset.Icc 0 (8*t)).card:ℝ) * Real.exp (-margin b t)

structure Sound (b t : ℕ) (p : ℝ) : Prop where
  base : 2 ≤ b
  late : 42*b+1 ≤ t
  nn : 0 ≤ p
  fine : (b:ℝ)^6 * (2*p) ≤ η

def excess (b t i : ℕ) (X : Point → Prop) := mark (cut b t i < number b (height t-i) i X)

lemma Sound.excess_rate (h : Sound b t p) (hi : i ∈ Finset.Icc 0 (8*t)) :
    Rate (region b (height t)) (2*p) (excess b t i) (Real.exp (-margin b t)) := by
  have hh : i ≤ height t := (Finset.mem_Icc.mp hi).2.trans (Nat.le_add_left _ _)
  have hn := h.nn
  let u := vol b (height t-i) * η^(2^i : ℕ)
  have hu := (many_boxes ((show 1 ≤ 2 by decide).trans h.base) (by positivity) h.fine
    (height t-i) i).scale (Real.exp_pos (-(u + margin b t))).le
  rw [Nat.sub_add_cancel hh] at hu
  refine hu.inflate (Finset.Subset.refl _) ?_ (fun _ => mark_nn _) ?_
  · rw [← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by unfold u;ring))
  · intro X
    unfold excess mark
    split_ifs with he
    · rw [← Real.exp_add]
      exact Real.one_le_exp_iff.mpr (by unfold cut at he;unfold u;linarith)
    exact by positivity

theorem Sound.ruin_rate (h : Sound b t p) :
    Rate (region b (height t)) (2*p) (ruin b t) (bill b t) := by
  have h1 := Rate.sum (A := Finset.Icc 0 (8*t)) (F := excess b t)
    (u := fun _ => Real.exp (-margin b t)) fun _ hi => h.excess_rate hi
  refine h1.inflate (Finset.Subset.refl _) ?_ (fun _ => mark_nn _) ?_
  · rw [Finset.sum_const,nsmul_eq_mul,bill]
  · intro X
    exact mark_union (Finset.Icc 0 (8*t))
      (q := fun i => cut b t i < number b (height t-i) i X)
      (fun he => by
        by_contra! hn
        exact he (threshold h.base h.late X hn))

end Bulk.Surge
