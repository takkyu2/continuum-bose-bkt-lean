module

public import Bulk.RouteBunch

/-! # A product measure on independent four-way marks -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


def draw (w : ι → Paint → ℝ) (c : ι → Paint) := ∏ i, w i (c i)

lemma draw_unit {w : ι → Paint → ℝ} (h : ∀ i, UnitLaw (w i)) : UnitLaw (draw w) := by
  refine ⟨fun _ => Finset.prod_nonneg fun i _ => (h i).nn _,?_⟩
  unfold draw
  rw [← Fintype.prod_sum w]
  simp [fun i => (h i).prob]

lemma draw_prod (w : ι → Paint → ℝ) (u : ι → Paint → ℝ) :
    avg (draw w) (draw u) = ∏ i, avg (w i) (u i) := by
  unfold avg draw
  simp_rw [← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum (fun i c => w i c * u i c)]

def rebate (d : Way) (c : Paint) := if c = some d then (1/2:ℝ) else 1

lemma rebate_nn (d : Way) (c : Paint) : 0 ≤ rebate d c := by
  unfold rebate;split <;> norm_num

lemma rebate_mean {w : Paint → ℝ} (hw : UnitLaw w) (d : Way) :
    avg w (rebate d) = 1 - w (some d) / 2 := by
  have h (c : Paint) : w c * rebate d c = w c - if c = some d then w c / 2 else 0 := by
    unfold rebate;split <;> ring
  unfold avg
  simp_rw [h,Finset.sum_sub_distrib,hw.prob]
  simp

def column (X : ι → Point) (z : Point) := Finset.univ.filter fun i => X i = z

omit [DecidableEq ι] in
lemma rebate_prod (X : ι → Point) (c : ι → Paint) (z : Point) (d : Way) :
    ∏ i ∈ column X z, rebate d (c i) = (1/2:ℝ)^(bunch X c z d).card := by
  unfold rebate column bunch
  rw [← Finset.prod_filter,Finset.filter_filter,Finset.prod_const]

variable {w : ι → Paint → ℝ} {X : ι → Point} {r : ℝ} {M : ℕ} {z : Point}

def Ready (X : ι → Point) (w : ι → Paint → ℝ) (r : ℝ) (M : ℕ) (z : Point) :=
  ∃ I ⊆ column X z, I.card = M ∧ ∀ i ∈ I, ∀ d, r ≤ w i (some d)

omit [DecidableEq ι] in
lemma estimate_column (hw : ∀ i, UnitLaw (w i)) (h : Ready X w r M z) (d : Way) :
    ∏ i ∈ column X z, avg (w i) (rebate d) ≤ (1 - r/2)^M := by
  obtain ⟨I,hi,hc,hr⟩ := h
  have h0 (i) : 0 ≤ avg (w i) (rebate d) := (hw i).nonneg (rebate_nn d)
  have h1 (i) : avg (w i) (rebate d) ≤ 1 := by
    rw [rebate_mean (hw i)];linarith [(hw i).nn (some d)]
  rw [← Finset.prod_sdiff hi,← hc,← Finset.prod_const]
  have h2 (A : Finset ι) : ∏ i ∈ A, avg (w i) (rebate d) ≤ 1 := by
    simpa using (Finset.prod_le_prod₀ (s := A) (fun i _ => h0 i) (fun i _ => h1 i))
  refine le_trans (mul_le_mul_of_nonneg_right (h2 _) (Finset.prod_nonneg fun i _ => h0 i)) ?_
  rw [one_mul]
  refine Finset.prod_le_prod₀ (fun _ _ => h0 _) fun i he => ?_
  rw [rebate_mean (hw i)];linarith [hr i he d]

end Bulk.Route
