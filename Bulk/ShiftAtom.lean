module

public import Bulk.ShiftTrace

/-! # Only the target can account for the remaining positive share -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Classical
open scoped ENNReal
open Bulk.Cut

open Bulk.Vector Bulk.Limit Bulk.Block
variable {v : Space → ℝ≥0∞} {L T : ℝ} {n m j r : ℕ}
open Bulk.Winding Bulk.Cube Bulk.Axes
open scoped Nat
variable {z : Space} {w : Fin 3 → ℤ} {D J H t : ℝ}

def width (ρ T : ℝ) := Real.sqrt (48*ρ/(T*share))

lemma width_pos {ρ : ℝ} (hρ : 0 < ρ) (hT : 0 < T) : 0 < width ρ T := by
  unfold width
  have := share_pos
  positivity

lemma price_atom {ρ : ℝ} (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ)
    (hn : 0 < n) (hn' : (n:ℝ) ≤ 2*ρ*L^3)
    (hz : Function.Injective (code z)) (hJ : 0 ≤ J)
    (h : share/2 * (partitionFunction v L T n 0).re ≤
      closedSum L n (fun u => price z w (width ρ T * Real.sqrt L) J (projected z u))
        (planeKernel v L (1/T))) : share/4 ≤ J * windProb v L T n w := by
  let Z := (partitionFunction v L T n 0).re
  have hp : 0 < Z := Tag.partition_pos hv hL hT n
  have hs := share_pos
  have hw := width_pos hρ hT
  have hprice := h.trans (price_trace hv hL hT hz (by positivity) hJ)
  have hsum : (∑ i, moment v L T n (basis i)) / (width ρ T * Real.sqrt L)^2 ≤ share/4 * Z := by
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (s:=Finset.univ)
      fun i _ => bound_moment hv hL hT hn i) (sq_nonneg _)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change (3:ℕ)*(2*(n:ℝ)/(L^2*T)*Z) / (width ρ T * Real.sqrt L)^2 ≤ _
    rw [div_le_iff₀ (by positivity),mul_pow,width,Real.sq_sqrt (by positivity),Real.sq_sqrt hL.le]
    field_simp
    norm_num
    linarith
  apply le_of_mul_le_mul_right _ hp
  change share/2 * Z ≤ _ + J * (windProb v L T n w * Z) at hprice
  linarith only [hprice,hsum]

end Bulk.RelayShift
