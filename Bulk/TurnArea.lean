module

public import Bulk.TurnCells
public import Bulk.ChoicePoint

/-! # Two sets occupying most of one cell produce a positive matrix entry -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route
open scoped ENNReal
open Bulk.Cubic (Vertex)



variable {s : ℝ} {z : Point} {A B : Space → Prop} {C D : Set Space}

def covers (s : ℝ) (z : Point) (P : Space → Prop) :=
  ∃ C : Set Space, C ⊆ planeBox s (loc z) ∧ MeasurableSet C ∧
    ENNReal.ofReal ((1-1/4) * s^3) ≤ volume C ∧ ∀ x ∈ C, P x

lemma usable_area (hs : 0 < s) (h1 : C ⊆ planeBox s (loc z)) (h2 : D ⊆ planeBox s (loc z))
    (hD : MeasurableSet D)
    (h3 : ENNReal.ofReal ((1-1/4) * s^3) ≤ volume C)
    (h4 : ENNReal.ofReal ((1-1/4) * s^3) ≤ volume D) :
    ENNReal.ofReal (s^3/2) ≤ volume (C ∩ D) := by
  have h := add_le_add h3 h4
  rw [← measure_union_add_inter C hD] at h
  have hv := (measure_mono (union_subset h1 h2) (μ := volume)).trans_eq
    (Choice.volume_planeBox hs _)
  have h5 := h.trans (add_le_add hv le_rfl)
  rw [← ENNReal.ofReal_add (by norm_num;positivity) (by norm_num;positivity),
    show (1-1/4) * s^3 + (1-1/4) * s^3 = s^3+s^3/2 by ring,
    ENNReal.ofReal_add (by positivity) (by positivity)] at h5
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h5

lemma covers.integral (ha : covers s z A) (hb : covers s z B) (hs : 0 < s)
    {lam : ℝ} (hl : 0 < lam) {f : Space → ℝ≥0∞}
    (h : ∀ x, A x → B x → ENNReal.ofReal (lam/s^3) ≤ f x) :
    ENNReal.ofReal (lam/2) ≤ ∫⁻ x, f x := by
  obtain ⟨C,h1,hC,h3,ha⟩ := ha
  obtain ⟨D,h2,hD,h4,hb⟩ := hb
  have hv := usable_area hs h1 h2 hD h3 h4
  have hh : lam/2 = (lam/s^3) * (s^3/2) := by field_simp
  rw [hh, ENNReal.ofReal_mul (by positivity)]
  refine le_trans (mul_le_mul_right hv _) ?_
  rw [← setLIntegral_const]
  exact le_trans (setLIntegral_mono' (hC.inter hD) fun x hx => h x
    (ha x hx.1) (hb x hx.2)) (setLIntegral_le_lintegral _ _)

end Bulk.Turn
