module

public import Bulk.BeaconSolve
public import Bulk.BeaconCount

/-! # Lower bound for the same-cycle statistic of the unmarked physical permutation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn.Beacon
open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J b m k N : ℕ} {X : Par} {p q ε η D H r : ℝ}


open Cut Limit
open scoped Nat

variable {T y z : ℝ} {R : Setting} [NeZero X.N] [NeZero n] {W : Mix n j}

theorem Fits.bound (h : Fits X R H j) (hv : IsRepulsive X.v)
    (hp : (R.b:ℝ)^6 * (2*R.p) ≤ 1/2) (hq : R.p/16 ≤ 1)
    (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K (R.p/16) G (W G))
    (hα : 0 < X.α) (hα' : X.α ≤ 1) (hT : 0 < T) (hj : 2*(j+1) ≤ J)
    (hh : X.h = 1/T/((J:ℝ)+1)) (hr : X.r₀ ≤ r) (hf : Rare X n j J T r R.p hj)
    (hz : 0 ≤ z) (he : Enough X R n z y)
    (hy : ENNReal.ofReal y ≤ Yield X n j J T (R.p/16) hj) :
    Tag.z X.v X.L T X.m J (n := n) (fun _ => z) ≤ Tag.z X.v X.L T X.m J (n := n) same := by
  have hN : 0 < X.N := NeZero.pos _
  have hL : 0 < X.L := by unfold Par.L; have := h.good.side;positivity
  have hZ : gridPart X.v X.L T X.m J n = torusPart X.v X.L T X.m J n :=
    part_planeLegs_eq _ hv.measurable hL (by positivity) _ _ _
  have hm := z_trace hv.measurable hw h.good hα.le hα' hT hj hh (fun _ => 1)
  simp only [Tag.z_const hv.measurable hT, ← hZ, ENNReal.ofReal_one, mul_one, one_mul] at hm
  have ht := Fits.trace_estimate hv.measurable hw h hT J
  have hf' := trace_rare h.good hv h.price hw hT hj hh hr hf
  have hfin := GridLower.gridPart_ne_top hv.measurable hL hT X.m J n
  have hl := (mul_le_mul_right hy _).trans
    (total_count hv hw h.good (div_nonneg h.price.le (by norm_num)) hq hT hj hh)
  have h1 := h.lower hα hp hz hfin he ht hm hf' hl (total_pairs hv.measurable hw h.good hα.le hα' T J)
  change _ ≤ ∑ π, trace X W T J π ∅ * ENNReal.ofReal (same π) at h1
  rw [z_trace hv.measurable hw h.good hα.le hα' hT hj hh same] at h1
  have hn : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  apply (ENNReal.mul_le_mul_iff_right hn (ENNReal.natCast_ne_top _)).mp
  rw [Tag.z_const hv.measurable hT,← hZ,mul_comm (ENNReal.ofReal _),← mul_assoc]
  exact h1

end Bulk.Turn.Beacon
