module

public import Bulk.RailBoard

/-! # Splitting a positive entry into four pairs of equal offers -/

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


omit [Fintype ι] [DecidableEq ι] [NeZero k] in
lemma Bounded.real (h : Bounded D r) {d t} (he : Valid D i j d t) :
    8*r ≤ (D.val i j).toReal := by
  have h₁ := h.pos
  have h₂ := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (h.upper i j))
    (h.lower _ _ _ _ he)
  rwa [ENNReal.toReal_ofReal (by positivity)] at h₂

omit [Fintype ι] [DecidableEq ι] [NeZero k] in
lemma Bounded.single (h : Bounded D r) (i j : ι) (d : Way) (t : Bool) :
    price D r i j d t ≤ 1/8 := by
  unfold price
  split
  · rename_i he
    have h₁ := h.real he
    have hp := h.pos
    rw [div_le_iff₀ (by linarith)]
    linarith
  norm_num

omit [Fintype ι] [DecidableEq ι] [NeZero k] in
lemma Bounded.nn (h : Bounded D r) (i j : ι) (d : Paint) (t : Bool) :
    0 ≤ ticket D r i j d t := by
  cases d with
  | none =>
    refine div_nonneg (sub_nonneg.mpr ?_) (by norm_num)
    refine (sum_le_sum fun d _ => sum_le_sum fun b _ => h.single i j d b).trans ?_
    rw [sum_const,card_univ,Route.ways,sum_const,card_univ,Fintype.card_bool];norm_num
  | some d =>
    rw [ticket,price]
    split
    · exact div_nonneg h.pos.le ENNReal.toReal_nonneg
    exact le_rfl

omit [Fintype ι] [DecidableEq ι] [NeZero k] in
lemma Bounded.unit (h : Bounded D r) (i j : ι) : UnitLaw (odds D r i j) := by
  refine ⟨fun _ => sum_nonneg fun _ _ => h.nn ..,?_⟩
  rw [Fintype.sum_option]
  simp only [odds,ticket,Fintype.sum_bool]
  ring

omit [Fintype ι] [DecidableEq ι] [NeZero k] in
lemma Bounded.full (h : Bounded D r) (he : Capable D i j) (d : Way) :
    r ≤ odds D r i j (some d) := by
  have h₁ := h.real (he d false)
  have hp := h.pos
  have h₂ := ENNReal.toReal_mono ENNReal.one_ne_top (h.upper i j)
  rw [ENNReal.toReal_one] at h₂
  refine le_trans ?_ (single_le_sum (f:=ticket D r i j (some d))
    (fun _ _ => h.nn ..) (mem_univ false))
  rw [ticket,price,ite_eq_left (he d false),le_div_iff₀ (by linarith)]
  nlinarith

end Bulk.Rail
