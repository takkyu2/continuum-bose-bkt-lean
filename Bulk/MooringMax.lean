module

public import Bulk.MooringDyadic

/-! # Uniform upper bounds on the even traces -/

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


structure Ceiling (A : Ker μ) (f : Space → ℝ≥0∞) (V E : ℝ≥0∞) : Prop where
  pad : Pad A f V
  sym : star A = A
  row_le : ∀ x, row A x ≤ 1
  high : ∀ x y, A.1 x y ≤ E
  height : E ≠ ∞
  volume : V ≠ ∞

lemma Ceiling.power (h : Ceiling A f V E) (n : ℕ) (x y : Space) :
    (run A n).1 x y ≤ E := by
  unfold run
  generalize n-1 = k
  induction k generalizing x with
  | zero => exact h.high _ _
  | succ k ih =>
    rw [pw,Chessboard.mul_apply]
    refine le_trans (lintegral_mono (μ:=μ) (fun z => mul_le_mul_right (ih z) (A.1 x z))) ?_
    erw [lintegral_mul_const _ (A.measurable_comp measurable_const measurable_id)]
    exact mul_le_of_le_one_left' (h.row_le x)

lemma Ceiling.bound (h : Ceiling A f V E) (n : ℕ) : zed A n ≤ V*E := by
  have he := h.pad.powers (2*n)
  refine le_trans ?_ (mul_le_mul_left h.pad.size _)
  erw [← lintegral_mul_const _ (h.pad.meas.mul h.pad.meas)]
  refine lintegral_mono fun x => ?_
  refine le_trans ?_ (mul_le_mul_right (h.power (2*n) x x) (f x * f x))
  rw [mul_assoc,he.hits,he.hits]

lemma Ceiling.fin (h : Ceiling A f V E) (n : ℕ) (_ : 0 < n) : zed A n ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top h.volume h.height) (h.bound n)

lemma Ceiling.smooth (h : Ceiling A f V E) (hn : 0 < n) (x y : Space) :
    (run A (2*(1+n))).1 x y ≤ E * zed A n :=
  Brook.smooth h.sym one_pos hn (fun x => h.power _ x x) x y

lemma Ceiling.odd (h : Ceiling A f V E) (hn : 0 < n) (x y : Space) :
    (run A (1+2*(1+n))).1 x y ≤ E * zed A n := by
  rw [run_add A one_pos (by omega),Chessboard.mul_apply]
  refine le_trans (lintegral_mono (μ:=μ) (fun z =>
    mul_le_mul_right (h.smooth hn z y) ((run A 1).1 x z))) ?_
  erw [lintegral_mul_const _ ((run A 1).measurable_comp measurable_const measurable_id)]
  exact mul_le_of_le_one_left' (h.row_le x)

def scale (A : Ker μ) (n : ℕ) := if n = 0 then (1:ℝ≥0∞) else zed A n

theorem Ceiling.arc (h : Ceiling A f V E) (m : ℕ) :
    ∃ n : ℕ, 2*n ≤ m ∧ m ≤ 2*n+3 ∧ ∀ x y, (run A m).1 x y ≤ E*scale A n := by
  by_cases hm : m ≤ 3
  · refine ⟨0,by omega,by omega,?_⟩
    simp only [scale,↓reduceIte,mul_one]
    exact h.power m
  let n := m/2-1
  have hn : 0 < n := by unfold n;omega
  refine ⟨n,by unfold n;omega,by unfold n;omega,?_⟩
  rw [scale,ite_eq_right hn.ne']
  rcases (show m = 2*(1+n) ∨ m = 1+2*(1+n) by unfold n;omega) with he|he
  · rw [he];exact h.smooth hn
  rw [he];exact h.odd hn

end Bulk.Mooring
