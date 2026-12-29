module

public import Gas.GaugeSlice
public import BoseGas2D.Gas.IdealRegionForm
public import BoseGas2D.Gas.FieldBoundBoxes

/-! # Counting a tagged point on the torus in either of two translated boxes -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Gauge
open RareArms Chessboard

variable {L : ℝ} {n k : ℕ}

def spot (L : ℝ) (c : Fin 2 → ZMod k) (y : Plane) : ℝ≥0∞ := if boxOf L k y = c then 1 else 0

lemma measurable_spot (L : ℝ) (c : Fin 2 → ZMod k) : Measurable (spot L c) :=
  Measurable.ite (FieldBound.measurableSet_boxOf L k {c}) measurable_const measurable_const

lemma sum_spot (L : ℝ) (c : Fin 2 → ZMod k) (X : Fin n → Plane) :
    ((boxCount L k {c} X : ℕ) : ℝ≥0∞) = ∑ i, spot L c (X i) := by
  simp only [boxCount,Finset.natCast_card_filter,Finset.mem_singleton,spot]

lemma tag_integral (c : Fin 2 → ZMod k) (A : ConfKer (boxM L) (n+1)) :
    ((n+1:ℕ) : ℝ≥0∞) *
      (∫⁻ x in cell L, spot L c x * ∫⁻ Y, line A (Fin.cons x Y) ∂confM (boxM L) n) =
    ∫⁻ X, boxCount L k {c} X * line A X ∂confM (boxM L) (n+1) := by
  have hm (i : Fin (n+1)) : Measurable fun X : Fin (n+1) → Plane =>
      spot L c (X i) * line A X :=
    ((measurable_spot L c).comp (measurable_pi_apply i)).mul (line_measurable A)
  have eq (i : Fin (n+1)) :
      (∫⁻ X, spot L c (X i) * line A X ∂confM (boxM L) (n+1)) =
      ∫⁻ x in cell L, spot L c x * ∫⁻ Y, line A (Fin.cons x Y) ∂confM (boxM L) n := by
    rw [← lintegral_relabel (Equiv.swap i 0)]
    simp only [Function.comp_apply,Equiv.swap_apply_left,line_relabel]
    rw [Unfold.lintegral_pi_cons _ (hm 0)]
    refine lintegral_congr fun x => ?_
    simp only [Fin.cons_zero]
    rw [lintegral_const_mul' _ _ (show spot L c x ≠ ⊤ by unfold spot; split <;> simp)]
  simp_rw [sum_spot,Finset.sum_mul]
  rw [lintegral_finsetSum _ fun i _ => hm i]
  simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma tag_translate (hL : 0 < L) (c : Fin 2 → ZMod k) (A : ConfKer (boxM L) (n+1))
    (hp : IdealRegion.IsLattice L (line A)) (z : Plane) :
    ((n+1:ℕ) : ℝ≥0∞) *
      (∫⁻ x in cell L, spot L c (x+z) * ∫⁻ Y, line A (Fin.cons (x+z) Y) ∂confM (boxM L) n) =
    ∫⁻ X, boxCount L k {c} X * line A X ∂confM (boxM L) (n+1) := by
  have hm : Measurable (fun x : Plane => ∫⁻ Y, line A (Fin.cons x Y) ∂confM (boxM L) n) :=
    Measurable.lintegral_prod_right' (f := fun q : Plane × (Fin n → Plane) =>
      line A (Fin.cons q.1 q.2)) ((line_measurable A).comp
        (Unfold.measurable_cons measurable_fst measurable_snd))
  rw [← tag_integral c A]
  congr 1
  refine IdealRegion.lintegral_cell_add hL (F := fun x =>
    spot L c x * ∫⁻ Y, line A (Fin.cons x Y) ∂confM (boxM L) n) ((measurable_spot L c).mul hm) ?_ z
  intro u x
  simp only [spot,FieldBound.boxOf_add_period hL]
  exact congrArg (_ * ·) (lintegral_congr fun Y => IdealRegion.periodic_cons hp Y u x)

end BoseGas2D.Gas.Gauge
