module

public import Bulk.TurnExact
public import Bulk.TurnRare
public import Bulk.TurnCost
public import Bulk.GridLowerWeights

/-! # Largest actual permutation cycle at a prepared cut -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}
open Cut Limit


open scoped Nat
variable [NeZero X.N] [NeZero n] {W : Mix n j}

theorem Demand.bound (hd : Demand X b m k p) (h : Good X H j) (hv : IsRepulsive X.v)
    (hp : (b:ℝ)^6 * (2*p) ≤ 1/8)
    (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K (p/16) G (W G))
    (hα : 0 ≤ X.α) (hα' : X.α ≤ 1) (hT : 0 < T) (hj : 2*(j+1) ≤ J)
    (hh : X.h = 1/T/((J:ℝ)+1)) {r : ℝ} (hr : X.r₀ ≤ r) (hf : Rare X n j J T r p hj) :
    Tag.z X.v X.L T X.m J (n := n) (fun _ => 2 * (m:ℝ) * vol b k) ≤
      Tag.z X.v X.L T X.m J (n := n) longest := by
  have hN : 0 < X.N := NeZero.pos _
  have hL : 0 < X.L := by unfold Par.L; have := h.side;positivity
  have hZ : gridPart X.v X.L T X.m J n = torusPart X.v X.L T X.m J n :=
    part_planeLegs_eq _ hv.measurable hL (by positivity) _ _ _
  have hz := z_trace hv.measurable hw h hα hα' hT hj hh (fun _ => 1)
  simp only [Tag.z_const hv.measurable hT, ← hZ, ENNReal.ofReal_one, mul_one, one_mul] at hz
  have ht := Demand.trace hv.measurable hw h hd hT J
  have hb : 1 ≤ b := le_trans (by decide : 1 ≤ 24) hd.cal.bpos
  have hf' := trace_rare h hv hd.pos hw hT hj hh hr hf
  have hfin := GridLower.gridPart_ne_top hv.measurable hL hT X.m J n
  have hh' := ht.long hd.fits hb hd.pos.le hp hz hfin hf'
  rw [z_trace hv.measurable hw h hα hα' hT hj hh longest] at hh'
  have hn : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  apply (ENNReal.mul_le_mul_iff_right hn (ENNReal.natCast_ne_top _)).mp
  rw [Tag.z_const hv.measurable hT,← hZ,mul_comm (ENNReal.ofReal _),← mul_assoc]
  exact hh'

end Bulk.Turn
