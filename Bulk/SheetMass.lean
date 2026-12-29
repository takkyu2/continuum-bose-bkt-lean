module

public import Bulk.SheetMark

/-! # A fixed positive part of the tested mass must come from the specified winding -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sheet

open MeasureTheory Phase Limit Disk Record Classical
open Bulk.RelayShift (price price_nn price_le price_meas near inside alpha alpha_pos)
variable {ρ L T D J : ℝ} {n : ℕ} {z : Plane} {w : Fin 2 → ℤ}

def width : ℝ := 8/alpha

lemma width_pos : 0 < width := div_pos (by norm_num) alpha_pos

lemma charged (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T)
    (hn : (n+1:ℝ) ≤ 2*ρ*L^2)
    (hz : Function.Injective (code z)) (hJ : 0 ≤ J)
    (h : 1/2 ≤ boseMean ρ L T (n+1) (readout z w (width*√(ρ/T)) J)) :
    alpha^2/4 ≤ J * windProb ρ L T (n+1) w := by
  let D := width*√(ρ/T)
  have hp := lt_of_lt_of_le zero_lt_one hρ
  have hw := width_pos
  have hB : 0 < ρ/T := by positivity
  have ht := tail_second hρ hL hT hn (by unfold D; positivity : 0 ≤ D)
  have h' : 2*boseMean ρ L T (n+1) (tail D) ≤ alpha^2/4 := by
    unfold D width at ht
    rw [mul_pow,Real.sq_sqrt hB.le, mul_right_comm] at ht
    have h1 := (mul_le_mul_iff_left₀ hB).mp ht
    have hα := alpha_pos
    field_simp at h1
    unfold D width
    rw [div_mul_eq_mul_div]
    linarith only [h1,sq_nonneg alpha]
  have hread : Valid ρ L T (readout z w D J (n:=n+1)) := read_valid ρ hL hT hJ
  have htail := (tail_unit (n:=n+1) D).valid ρ hL hT
  have hrot := (tail_unit (n:=n+1) D).rotated.valid ρ hL hT
  have hmark := (mark_unit (n:=n+1) w).valid ρ hL hT
  have he := monotone hρ hL hT (scaled hread (alpha^2))
    ((htail.add hrot).add (scaled hmark J)) (charge_le hz w D J)
  rw [scale,linear (htail.add hrot) (scaled hmark J),linear htail hrot,symmetry,scale] at he
  change alpha^2/4 ≤ J * boseMean ρ L T (n+1) (mark w)
  change 1/2 ≤ boseMean ρ L T (n+1) (readout z w D J) at h
  linarith only [he,h',mul_le_mul_of_nonneg_left h (sq_nonneg alpha)]

end BoseGas2D.Gas.Sheet
