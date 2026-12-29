module

public import Bulk.FugacityActivity

/-! # The finite cycles and the iterated tail at the ideal critical scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fugacity

open Filter Topology Finset Tag AddOne
open scoped ENNReal
variable {x z q D : ℝ}

def law (x z : ℝ) (i : ℕ) := vacuum (i+1) * z^(i+1)/x

def Trial.prob (p : Trial) (i : ℕ) := len p.v p.L 1 p.n (i+1)

def beyond (v : Space → ℝ≥0∞) (L T : ℝ) (n B : ℕ) :=
  tagMean v L T n (fun j => if B < j then 1 else 0)

lemma complement {v : Space → ℝ≥0∞} {L T : ℝ} (hv : IsRepulsive v) (hL : 0 < L)
    (hT : 0 < T) (n B : ℕ) :
    beyond v L T n B = 1 - ∑ i ∈ range B, len v L T n (i+1) := by
  rw [eq_sub_iff_add_eq, len_sum]
  unfold beyond tagMean
  rw [← Tag.add]
  refine Eq.trans ?_ (mean_const hv hL hT (n+1) 1)
  congr 1
  funext π _
  by_cases h : B < (BoseGas2D.Gas.orbit π 0).card
  · simp [h,not_le.mpr h]
  · simp [h,le_of_not_gt h]

lemma prob_lim (hx : 0 < x) (hz : 0 < z) (h1 : z ≤ 1)
    (he : series z = min x critical) (i : ℕ) :
    Tendsto (fun p => p.prob i) (near x) (𝓝 (law x z i)) := by
  let D := x+1
  have hD : 0 < D := by unfold D; positivity
  have hc : Continuous (fun I => corrected D I (i+1)) := by unfold corrected; fun_prop
  have hlow : Tendsto (fun p => corrected D (strength p.v) (i+1)) (near x)
      (𝓝 (vacuum (i+1))) := by
    simpa [Function.comp_def, corrected] using ((hc.tendsto 0).comp (weak (x:=x)))
  have hhigh := (torus_lim (Nat.succ_pos i)).comp (period_lim (x:=x))
  have ht := segment_lim hx hz h1 he i
  have hmid : Tendsto (fun p => p.density * p.prob i) (near x)
      (𝓝 (vacuum (i+1) * z^(i+1))) := by
    have hh := (legal (x:=x)).and ((many hx i).and (dense.eventually_le_const
      (by dsimp [D];linarith : x < D)))
    have bounds (p : Trial) (h : (IsRepulsive p.v ∧ 1 ≤ p.L) ∧ i ≤ p.n ∧ p.density ≤ D) :=
      returns h.1.1 h.1.2 hD ((div_le_iff₀ (pow_pos (one_pos.trans_le h.1.2) 3)).mp h.2.2)
        h.2.1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlow.mul ht) (hhigh.mul ht)
      (hh.mono fun p h => (bounds p h).1) (hh.mono fun p h => (bounds p h).2)
  refine (hmid.div dense hx.ne').congr' ?_
  filter_upwards [dense.eventually (lt_mem_nhds hx)] with p hp
  exact mul_div_cancel_left₀ _ hp.ne'

lemma finite_lim (hx : 0 < x) (hz : 0 < z) (h1 : z ≤ 1)
    (he : series z = min x critical) (B : ℕ) :
    Tendsto (fun p => ∑ i ∈ range B, |p.prob i - law x z i|) (near x) (𝓝 0) := by
  have h := tendsto_finsetSum (range B) (fun i _ =>
    ((prob_lim hx hz h1 he i).sub_const (law x z i)).abs)
  simpa using h

lemma over_lim (hx : 0 < x) (hz : 0 < z) (h1 : z ≤ 1)
    (he : series z = min x critical) (B : ℕ) :
    Tendsto (fun p => beyond p.v p.L 1 p.n B) (near x)
      (𝓝 (1-∑ i ∈ range B, law x z i)) := by
  have h := tendsto_finsetSum (range B) (fun i _ => prob_lim hx hz h1 he i)
  exact (h.const_sub 1).congr' (legal.mono fun p hp =>
    (complement hp.1 (one_pos.trans_le hp.2) one_pos _ _).symm)

lemma escaped (hx : 0 < x) (hz : 0 < z) (h1 : z ≤ 1)
    (he : series z = min x critical) :
    Tendsto (fun B => 1-∑ i ∈ range B, law x z i) atTop (𝓝 (1-min x critical/x)) := by
  have hs := ((summable hz.le h1).hasSum.tendsto_sum_nat.div_const x).const_sub 1
  rw [← he]
  simpa only [series,law,sum_div] using hs

end Bulk.Fugacity
