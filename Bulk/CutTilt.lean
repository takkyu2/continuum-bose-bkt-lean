module

public import Bulk.CutMajor

/-! # Thermal sums through logarithmically many inverse interaction times -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Clip
open MeasureTheory Filter Topology Fugacity
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {k j m n i B : ℕ} {L T h J D x y ε η q z : ℝ}
open Finset
variable {A C r t b a w : ℝ}

lemma small_tilt (hC : 0 ≤ C) (he : 0 < ε) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D J : ℝ, critical ≤ D → 0 ≤ J → D * J^3 ≤ δ →
      (∑' i : ℕ, clip C (r*D*J) (i+1)) < critical + ε * D := by
  let M := ∑' i : ℕ, cover C (i+1)
  let A := max critical (M/ε)
  have hc := critical_pos
  have hA : 0 < A := hc.trans_le (le_max_left _ _)
  obtain ⟨η,hη,hh⟩ := Metric.eventually_nhds_iff.mp
    ((near_zero hC).eventually (gt_mem_nhds (lt_add_of_pos_right critical (mul_pos he hc))))
  refine ⟨(η/2)^3/(r^3*A^2),by positivity,fun D J hD hI h => ?_⟩
  have hd := hc.trans_le hD
  rcases le_total A D with h'|h'
  · have hu : M ≤ ε*D := (div_le_iff₀' he).mp ((le_max_right _ _).trans h')
    refine lt_of_le_of_lt (b:=M) ?_ (by linarith)
    exact Summable.tsum_le_tsum (fun i => (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]; exact cover_le C (r*D*J) i))
      (.of_norm_bounded (cover_sum C) (cover_le C _)) (cover_sum C)
  have ht : r*D*J < η := by
    apply lt_of_pow_lt_pow_left₀ 3 hη.le
    calc
      _ = D * J^3 * (r^3*D^2) := by ring
      _ ≤ D * J^3 * (r^3*A^2) := by gcongr
      _ ≤ (η/2)^3 := (le_div_iff₀ (by positivity)).mp h
      _ < η^3 := by gcongr; linarith
  refine (hh (show dist (r*D*J) 0 < η by rwa [Real.dist_eq,sub_zero,
    abs_of_nonneg (show 0 ≤ r*D*J by positivity)])).trans_le ?_
  gcongr

lemma tilt_box (hC : 0 ≤ C) (h : Fits C t B)
    (hm : (∑' i : ℕ, clip C t (i+1)) < x) :
    ∀ᶠ L : ℝ in atTop, (∑ i ∈ range B, torus L (i+1) * Real.exp (t*(i+1:ℕ))) < x := by
  have hs : Summable (fun i : ℕ => clip C t (i+1)) :=
    .of_norm_bounded (cover_sum C) (cover_le C t)
  have hu := hs.sum_le_tsum (range B) (fun i _ => mul_nonneg
    (vacuum_pos (Nat.succ_pos i)).le (Real.exp_pos _).le)
  have hl : Tendsto (fun L => ∑ i ∈ range B, torus L (i+1) * Real.exp (t*(i+1:ℕ))) atTop
      (𝓝 (∑ i ∈ range B, clip C t (i+1))) := by
    apply tendsto_finsetSum
    intro i hi
    rw [clip,min_eq_left (within hC h (Nat.succ_pos i) (mem_range.mp hi))]
    exact (torus_lim (Nat.succ_pos i)).mul_const _
  exact hl.eventually (gt_mem_nhds (hu.trans_lt hm))

end Bulk.Clip
