module

public import Bulk.RivuletGrid
public import Bulk.RivuletMix

/-! # Convergence of the tested traces through the common time mesh -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rivulet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}

variable {q : ℕ}

lemma extra_limit (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (hw : ∀ x, W x ≤ 1) (hR : 0 < R) (o : Space) (n : ℕ) :
    Tendsto (fun m => extra L t R W o n (meshMap hv hL t n (fine m))) atTop
      (𝓝 (extra L t R W o n (lifted v L t))) := by
  have hd := special_meas hW (mix_meas L R o) n
  have hu (P : Vec Space (n+1)) : special W (mix L R o) P ≤ 1 :=
    mul_le_one' (factors_le hw P) (mix_le hR _ _ _)
  exact ENNReal.Tendsto.const_mul ((wide_limit hv hL ht hd hu ENNReal.one_ne_top).comp refining)
    (Or.inr (ENNReal.natCast_ne_top _))

lemma disk_limit (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (hw : ∀ x, W x ≤ 1) (R : ℝ) (o : Space) (n : ℕ) :
    Tendsto (fun m => Inlet.trace L (n+1) (mark W (disk L R o))
        (meshMap hv hL t (n+1) (fine m))) atTop (𝓝 (Current.loadAt hv hL ht W R n o)) := by
  have hd : Measurable (disk L R o) := inner_meas _ _ measurable_const measurable_id
  rw [← local_mark hv hL ht hW]
  exact (mesh_limit hv hL ht (mark_meas hW hd _) (mark_le hw _ _ _)
    (ENNReal.natCast_ne_top _)).comp refining

lemma base_limit (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (hw : ∀ x, W x ≤ 1) (n : ℕ) :
    Tendsto (fun m => Inlet.trace L n (factors W) (meshMap hv hL t n (fine m))) atTop
      (𝓝 (total v L t W n)) := by
  rw [← plain hv hL ht hW]
  exact (mesh_limit hv hL ht (factors_meas hW) (factors_le hw) ENNReal.one_ne_top).comp refining

lemma charge_fin (i k : ℕ) (a b : ℝ) : charge i k a b ≠ ∞ := by unfold charge;finiteness

lemma expense_fin (k : ℕ) (s T : ℝ) (v : Space → ℝ≥0∞) : expense k s T v ≠ ∞ := by
  unfold expense;finiteness

end Bulk.Rivulet
