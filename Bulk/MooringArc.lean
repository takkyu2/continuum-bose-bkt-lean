module

public import Bulk.MooringRatio

/-! # Bounds after marking one or two blocks of a long closed chain -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Mooring
open MeasureTheory Finset
open scoped ENNReal Nat
open Chessboard RareArms Brook
variable {μ : Measure Space} [SigmaFinite μ] {A B : Ker μ}
    {x y z o : Space} {f : Space → ℝ≥0∞}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V W C D E : ℝ≥0∞}
    {v : Space → ℝ≥0∞}


structure Control (A : Ker μ) (C E : ℝ≥0∞) : Prop where
  budget : Budget A C
  arc : ∀ m, ∃ n : ℕ, 2*n ≤ m ∧ m ≤ 2*n+3 ∧ ∀ x y, (run A m).1 x y ≤ E*scale A n

lemma control (h : Ceiling A f V E) (hV : 0 < V)
    (hb : U*V ≤ sumAll A) (hC : 1 ≤ C) (hc : V*E ≤ C) (hu : 1 ≤ C*U^4) :
    Control A C E := by
  refine ⟨⟨h.sym,h.fin,hC,(h.bound 1).trans hc,hu.trans ?_⟩,h.arc⟩
  exact mul_le_mul_right (Mooring.floor h.pad h.sym hV h.volume hb 1) _

lemma Control.one (h : Control A C E) (hr : 6 ≤ r) (hm : m ≤ 2*r)
    (hm' : 2*r ≤ m+2) (x y : Space) :
    (run A m).1 x y ≤ E*C^11*zed A r := by
  obtain ⟨n,hn,hn',hu⟩ := h.arc m
  rw [mul_assoc]
  exact (hu x y).trans (mul_le_mul_right (h.budget.single hr (by omega) (by omega)) _)

lemma Control.two (h : Control A C E) (hr : 6 ≤ r) (hm : n+m+2 = 2*r)
    (x y z o : Space) :
    (run A n).1 x y * (run A m).1 z o ≤ E^2*C^11*zed A r := by
  obtain ⟨i,hi,hi',hu⟩ := h.arc n
  obtain ⟨j,hj,hj',hv⟩ := h.arc m
  refine (mul_le_mul' (hu x y) (hv z o)).trans ?_
  rw [mul_mul_mul_comm,← sq,mul_assoc]
  exact mul_le_mul_right (h.budget.two hr (by omega) (by omega)) _

end Bulk.Mooring
