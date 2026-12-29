module

public import Bulk.RouteAllowed

/-! # A symmetry of the marked component without any loss in total mass -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


open scoped ENNReal
namespace Table

def entry (D : Table ι) (r : ℝ) (t : State ι) (i : ι) :=
  D.val i (t.1 i) * ENNReal.ofReal (D.odds r i (t.1 i) (t.2 i))

def law (D : Table ι) (r : ℝ) (π : Perm ι) (i : ι) := D.odds r i (π i)

def total (D : Table ι) (π : Perm ι) := D.back π * ∏ i, D.val i (π i)

def marked (D : Table ι) (r : ℝ) := mixture D.total (D.law r)

variable {D : Table ι} {r : ℝ} {t : State ι} {α β : Perm ι}

omit [DecidableEq ι] in
lemma Bounded.product (h : D.Bounded r) (t : State ι) :
    D.marked r t = D.back t.1 * ∏ i, D.entry r t i := by
  unfold marked mixture jointMeasure total draw entry law
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (h.unit _ _).nn _),
    Finset.prod_mul_distrib,mul_assoc]

omit [DecidableEq ι] in
lemma Bounded.outside (h : D.Bounded r) (he : ¬D.Allowed t) : D.marked r t = 0 := by
  unfold Allowed at he
  push Not at he
  obtain ⟨i,d,hi,hf⟩ := he
  rw [h.product]
  apply mul_eq_zero_of_right
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by
    rw [entry,hi,odds,offer,ite_eq_right hf,ENNReal.ofReal_zero,mul_zero])

omit [Fintype ι] [DecidableEq ι] in
lemma Bounded.entry_move (h : D.Bounded r) (hl : Legal D.cell t α β)
    (he : D.Allowed t) (i : ι) :
    D.entry r t i = D.entry r (move α β t) i := by
  have h1 := (allowed_move hl).mpr he
  have hh : (move α β t).2 i = none ↔ t.2 i = none := same_off hl.1 i
  cases hi : t.2 i with
  | none =>
    rw [entry,entry,hh.mpr hi,hi]
    rw [show (move α β t).1 i = t.1 i from both_off hl.1 hl.2 hi]
  | some d =>
    obtain ⟨d',hi'⟩ := Option.ne_none_iff_exists'.mp (mt hh.mp (by simp [hi]))
    rw [entry,entry,hi,hi',h.equal_mass (he _ _ hi),h.equal_mass (h1 _ _ hi')]

omit [DecidableEq ι] in
theorem Bounded.symmetric (h : D.Bounded r) : Symmetric D.cell (D.marked r) := by
  intro t α β hl
  by_cases he : D.Allowed t
  · rw [h.product,h.product,back_move hl he]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => h.entry_move hl he i)
  · rw [h.outside he,h.outside (mt (allowed_move hl).mp he)]

end Table

end Bulk.Route
