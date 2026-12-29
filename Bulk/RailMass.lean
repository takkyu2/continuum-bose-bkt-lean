module

public import Bulk.RailOdds

/-! # The law of the directions and binary choices -/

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


omit [NeZero k]

def draw (D : Board ι k) (r : ℝ) (π : Perm ι) (c : ι → Paint) (a : ι → Bool) :=
  ∏ i, ticket D r i (π i) (c i) (a i)

def mass (D : Board ι k) (r : ℝ) (π : Perm ι) (c : ι → Paint) (a : ι → Bool) :=
  total D π * ENNReal.ofReal (draw D r π c a)

def palette (D : Board ι k) (r : ℝ) (π : Perm ι) (i : ι) := odds D r i (π i)

def Allow (D : Board ι k) (π : Perm ι) (c : ι → Paint) (a : ι → Bool) :=
  ∀ i d, c i = some d → Valid D i (π i) d (a i)

lemma Bounded.bits (h : Bounded D r) (π : Perm ι) (c : ι → Paint) :
    ∑ a, mass D r π c a =
      total D π * ENNReal.ofReal (Route.draw (palette D r π) c) := by
  unfold mass draw Route.draw palette odds
  rw [← mul_sum,← ENNReal.ofReal_sum_of_nonneg (fun a _ => prod_nonneg fun _ _ => h.nn ..)]
  rw [← Fintype.prod_sum (fun i => ticket D r i (π i) (c i))]

omit [Fintype ι] [DecidableEq ι] in
lemma Bounded.equal (h : Bounded D r) {d t} (he : Valid D i j d t) :
    D.val i j * ENNReal.ofReal (ticket D r i j (some d) t) = ENNReal.ofReal r := by
  have hr := h.pos
  have hm := h.real he
  have h₁ := ne_top_of_le_ne_top ENNReal.one_ne_top (h.upper i j)
  rw [ticket,price,ite_eq_left he,← ENNReal.ofReal_toReal h₁,ENNReal.toReal_ofReal
    ENNReal.toReal_nonneg,← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    mul_div_cancel₀ _ (by linarith : (D.val i j).toReal ≠ 0)]

omit [DecidableEq ι] in
lemma Bounded.factor (h : Bounded D r) (π : Perm ι) (c : ι → Paint) (a : ι → Bool) :
    mass D r π c a = D.back π * ∏ i,
      D.val i (π i) * ENNReal.ofReal (ticket D r i (π i) (c i) (a i)) := by
  rw [mass,total,draw,ENNReal.ofReal_prod_of_nonneg (fun _ _ => h.nn ..),
    prod_mul_distrib,mul_assoc]

omit [DecidableEq ι] in
lemma allowed (hu : mass D r π c a ≠ 0) : Allow D π c a := by
  intro i d hd
  by_contra he
  apply hu
  rw [mass,draw,prod_eq_zero (mem_univ i) (by rw [hd,ticket,price,ite_eq_right he]),
    ENNReal.ofReal_zero,mul_zero]

end Bulk.Rail
