module

public import Bulk.QuartzLower
public import Bulk.PinnedBound
public import Bulk.BrightGrid

/-! # A sharp conditional lower bound at finite time resolution -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Quartz
open MeasureTheory Set Classical Block Route Survive Turn Turn.Beacon Pinned
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D B : ℝ}
open Cut Limit
open scoped Nat


def wins (E : Event) (L : ℝ) (K : Tag.Kernel n) (R z : ℝ) :=
  mass Set.univ L K (fun _ => 1) ≤ mass E L K (fun _ => 1)*R →
    mass E L K (fun _ => 1)*z ≤ mass E L K same

variable [NeZero X.N] [NeZero n] {W : Mix n j} {R : Setting}

set_option maxHeartbeats 800000 in
theorem on_grid (E : Event) (h : Fits X R H j) (hv : IsRepulsive X.v)
    (hp : Sieve.Fine R.b R.p) (hp' : R.p ≤ δ)
    (hk : R.k ≠ 0) (hl : 1 ≤ R.p*2^R.k) (hd : 0 < δ) (hd' : δ ≤ 1/100)
    (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K (R.p/16) G (W G))
    (hα : 0 < X.α) (hα' : X.α ≤ 1) (hT : 0 < T) (hj : 2*(j+1) ≤ J)
    (hh : X.h = 1/T/((J:ℝ)+1)) (hf : Rare X n j J T X.r₀ R.p hj)
    (hz : 0 ≤ z) (he : Enough X R n z ((1-6*δ)*(n*X.α)))
    (hy : gridMean X.v X.L T X.m (Iris.lost X (R.p/16) δ hj (n:=n)) ≤ ENNReal.ofReal (4/(X.N:ℝ)^3)) :
    wins E X.L (gridKernel (ι := Fin n) (energy X.v X.L X.m) X.h J) (R.p/4*vol R.b R.k) z := by
  intro hr
  have hN : 0 < X.N := NeZero.pos _
  have hL : 0 < X.L := by unfold Par.L;have := h.good.side;positivity
  have ht := trace_estimate hv.measurable hw E h hT J
  have hf' := trace_rare h.good hv h.price hw hT hj hh le_rfl hf
  have hfin := GridLower.gridPart_ne_top hv.measurable hL hT X.m J n
  have heu (V) := (Finset.sum_le_sum fun π _ => ptrace_le E X W T J π V).trans (hf' V)
  have hpay := price (E:=E) hv hw h.good hα.le hα' (by have := h.price;positivity)
    (by linarith) hT hj hh δ
  have hsize := Bright.cells_volume h.complete
  have hpos : 0 < vol R.b R.k := by rw [hsize];positivity
  have hg := isDominated_gridKernel (ι := Fin n) hv.measurable X.L (one_div_pos.mpr hT) X.m J
  rw [← hh] at hg
  have hc := mass_nn E X.L hg (fun _ => zero_le_one)
  have htrace := trace_total E hv.measurable hw h.good hα.le hα' hT hj hh
  have hZ : ∑ π, ptrace E X W T J π ∅ ≠ ⊤ := by rw [htrace];exact ENNReal.ofReal_ne_top
  have hr' : (n ! : ℝ≥0∞) * gridPart X.v X.L T X.m J n ≤
      (∑ π, ptrace E X W T J π ∅) * ENNReal.ofReal (R.p/4*vol R.b R.k) := by
    rw [grid_total hw h.good hv hα.le hα' hT hj hh,htrace,← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal hr
  rw [← hsize] at hy
  have hy' := restore hd hd' hα.le hZ hpay (remove hpos h.price hp' hr' hy)
  have hfee := Sieve.Sharp.absorbed (Braid.calibrated h.refined).bpos hp h.price hl hk
    h.complete.le hfin (atoms E hv.measurable hw J T) heu
    (hr'.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by linarith [h.price] : R.p/4 ≤ R.p) hpos.le)) _))
  have h₁ := lower h hα hz hZ he ht rfl hfee hy'
    (total_pairs hv.measurable hw E h.good hα.le hα' T J)
  change _ ≤ ∑ π, ptrace E X W T J π ∅ * ENNReal.ofReal (same π) at h₁
  have hn : ∀ π : Perm (Fin n), 0 ≤ same π := fun π => Table.collisions_nn π .univ
  rw [htrace,trace_mass E hv.measurable hw h.good hα.le hα' hT hj hh hn,← ENNReal.ofReal_mul hc] at h₁
  exact (ENNReal.ofReal_le_ofReal_iff (mass_nn E X.L hg hn)).mp h₁

end Bulk.Quartz
