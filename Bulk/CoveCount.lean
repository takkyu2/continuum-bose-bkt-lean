module

public import Bulk.CoveChain
public import Bulk.FugacityHeat

/-! # The sum of any fixed number of free returns is bounded by the critical density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

open Fugacity

lemma rate_scaled (hT : 0 < T) (hL : 0 < L) (i : ℕ) :
    rate L T i 0 0 = thermal T * torus (√T*L) (i+1) := by
  have hb := Real.sqrt_pos.mpr hT
  have hi : 0 < ((i+1:ℕ):ℝ) := by positivity
  rw [rate,sub_self,torus,pheat,← ofReal_periodicHeat (mul_pos hb hL) hi,
    ENNReal.toReal_ofReal (periodicHeat_nonneg hi _ _)]
  unfold periodicHeat
  rw [← tsum_mul_left]
  refine tsum_congr fun u => ?_
  have hp : period (√T*L) u = √T • period L u := by
    ext; simp [period,mul_assoc]
  rw [zero_add,zero_add,hp,heat_units hT hi]

lemma rate_lim (hT : 0 < T) (i : ℕ) :
    Tendsto (fun L : ℝ => rate L T i 0 0) atTop (𝓝 (thermal T * vacuum (i+1))) := by
  have ht := (torus_lim (k:=i+1) (by omega)).comp
    (tendsto_id.atTop_mul_const (Real.sqrt_pos.mpr hT))
  refine (ht.const_mul (thermal T)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  rw [rate_scaled hT hL,mul_comm (√T)]
  rfl

lemma price (hT : 0 < T) (he : 0 < ε) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∑ i ∈ range k, rate L T i 0 0 ≤ critical * (√T)^3 + ε := by
  have hp := thermal_pos hT
  have ht := tendsto_finsetSum (range k) (fun i _ => rate_lim hT i)
  have h : ∑ i ∈ range k, thermal T * vacuum (i+1) < critical * (√T)^3 + ε := by
    rw [← mul_sum,← Normal.thermal_eq hT,mul_comm critical]
    refine lt_add_of_le_of_pos (mul_le_mul_of_nonneg_left ?_ hp.le) he
    exact Summable.sum_le_tsum _ (fun i _ => (vacuum_pos (by omega)).le) vac_summable
  exact ht.eventually (ge_mem_nhds h)

end Bulk.Cove
