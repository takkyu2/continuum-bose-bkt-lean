module

public import Bulk.CoveRow

/-! # Pulling out an upper bound from either branch of the trace -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Half
open scoped ENNReal Nat
variable {S : Type} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν] {n : ℕ}

variable {F G : TraceFn S n} {c : ℝ≥0∞}

lemma total_le (h : ∀ X z Y, F X z Y ≤ c * G X z Y) (hm : nice G) (y : S) :
    total ν F y ≤ c * total ν G y := by
  have hh : Measurable (terms G y) := by
    simp_rw [show terms G y = fun X => ∑ p, endAt G y p X from funext (sort G y)]
    exact Finset.measurable_sum _ fun p _ => hm.endAt y p
  rw [total,total,mul_left_comm c,← lintegral_const_mul _ hh]
  refine mul_le_mul_right (lintegral_mono fun X => ?_) _
  rw [terms,terms,mul_sum]
  exact sum_le_sum fun _ _ => h _ _ _

open Surf Kernel Limit
variable {v : Space → ℝ≥0∞} {L T : ℝ}

lemma shut_le {G : TraceFn Space n} (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (y : Space) (h : ∀ X Y, G X y Y ≤ c * (Half.heat hv hL (one_div_pos.mpr hT) n).1 X Y) :
    shut (Half.box L) G y ≤ c * Z v L T n := by
  let ht := one_div_pos.mpr hT
  have hf : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hrow : Measurable fun X : Vec Space n => symHeat v L (1/T) X X :=
    (measurable_symHeat hv hL ht).comp (measurable_id.prodMk measurable_id)
  have htr := trace_symHeat hL ht hv n
  rw [← show (partitionFunction v L T n 0).re = _ from
    (congrArg Complex.re (partitionFunction_zero hv.measurable hL hT n)).trans (Complex.ofReal_re _),
    cellVol,Unfold.restrict_cell_pi] at htr
  rw [shut]
  refine le_trans (mul_le_mul_right (lintegral_mono (g:=fun X => c*symHeat v L (1/T) X X)
    (fun X => ?_)) _) ?_
  · dsimp only
    rw [← heat_bose hv hL ht,mul_sum]
    exact sum_le_sum fun π _ => h X _
  rw [lintegral_const_mul _ hrow,Half.box,htr,mul_left_comm _ c,
    ← mul_assoc ((n ! : ℝ≥0∞)⁻¹),ENNReal.inv_mul_cancel hf (ENNReal.natCast_ne_top _),one_mul]

end Bulk.Cove
