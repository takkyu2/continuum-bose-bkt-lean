module

public import Bulk.PruneContract
public import Bulk.PruneMarks
public import Bulk.RouteJoint

/-! # Positive correlated law and its product-test estimate -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Prune

open MeasureTheory Set
open scoped ENNReal

variable {ι : Type} [DecidableEq ι]

open Route Wire Classical
variable [Fintype ι] {Z : Finset ι → ℝ} {w : ι → Paint → ℝ}
variable {M : Model ι} {c : ℝ} {δ : ι → ι → ℝ} {q : ι → ℝ}
  {U S : Finset ι} {A B : ι → Set Space} {i : ι}

lemma marks_sum (Z : Finset ι → ℝ) (hw : ∀ i, UnitLaw (w i)) :
    ∑ a, marks Z w .univ a = Z .univ := by
  have he := marks_avg Z w (fun _ _ => 1) (fun _ => rfl)
  have hh : (fun i => 1 - avg (w i) (fun _ => 1)) = 0 := by
    funext i;rw [(hw i).const,sub_self];rfl
  rw [hh,poly_zero] at he
  simpa [avg,draw] using he

lemma Valid.marks_nn (h : Valid M c δ (omitCost w) A U) (hw : ∀ i, UnitLaw (w i))
    (a : ι → Paint) : 0 ≤ marks (M.Z A) w U a := by
  rw [marks_eq]
  exact mul_nonneg (Finset.prod_nonneg fun i _ => (hw i).nn _)
    (h.sub (Finset.filter_subset _ U)).stable.nn

lemma Valid.test (h : Valid M c δ (omitCost w) A .univ) (hw : ∀ i, UnitLaw (w i))
    (f : ι → Paint → ℝ) (hf : ∀ i, f i none = 1) (h0 : ∀ i x, 0 ≤ f i x)
    (h1 : ∀ i x, f i x ≤ 1) :
    avg (marks (M.Z A) w .univ) (draw f) ≤ M.Z A .univ * avg (draw w) (draw f) := by
  let q := fun i => 1 - avg (w i) (f i)
  have hv : Valid M c δ q A .univ := by
    refine h.smaller (fun i => sub_nonneg.mpr ((hw i).bound (h1 i))) ?_
    intro i
    refine sub_le_sub_left ?_ _
    have hs := Finset.single_le_sum (f := fun x => w i x * f i x)
      (fun x _ => mul_nonneg ((hw i).nn x) (h0 i x)) (Finset.mem_univ none)
    simpa [hf,avg] using hs
  rw [marks_avg _ _ _ hf,draw_prod]
  have he (i : ι) : 1 - q i = avg (w i) (f i) := by simp [q]
  have hh := hv.contract (fun i => sub_le_self _ ((hw i).nonneg (h0 i)))
  simp_rw [he] at hh
  exact hh

/-- The conditional choice of colors is immaterial on a zero-mass fiber. -/
lemma Valid.rebateLaw (h : Valid M c δ (omitCost w) A .univ) (hw : ∀ i, UnitLaw (w i)) :
    ∃ a, RebateLaw w a ∧ ∀ u, M.Z A .univ * a u = marks (M.Z A) w .univ u := by
  have hs := marks_sum (M.Z A) hw
  have hn := h.marks_nn hw
  rcases (M.nn .univ A).eq_or_lt with hz|hz
  · refine ⟨draw w,independent hw,fun u => ?_⟩
    have he := Finset.single_le_sum (fun a _ => hn a) (Finset.mem_univ u)
    rw [hs,← hz] at he
    rw [← hz,zero_mul,le_antisymm he (hn _)]
  let a := fun u => marks (M.Z A) w .univ u / M.Z A .univ
  have ha u : M.Z A .univ * a u = marks (M.Z A) w .univ u := mul_div_cancel₀ _ hz.ne'
  refine ⟨a, ⟨hw, ⟨fun u => div_nonneg (hn u) hz.le,?_⟩,?_⟩, ha⟩
  · unfold a
    rw [← Finset.sum_div,hs,div_self hz.ne']
  · intro f hf h0 h1
    apply le_of_mul_le_mul_left _ hz
    refine le_trans ?_ (h.test hw f hf h0 h1)
    unfold avg
    simp_rw [Finset.mul_sum, ← mul_assoc,ha]
    exact le_rfl

end Bulk.Prune
