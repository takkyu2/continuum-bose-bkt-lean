module

public import Bulk.CoveSlope
public import Bulk.SurfFinite

/-! # A uniform bound for the next finitely many ratios in a large box -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

open AddOne Surf

lemma near (hv : IsRepulsive v) (hD : 0 < D) (hT : 0 < T) (hw : 0 < w) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, ((n+1:ℕ):ℝ) ≤ D*L^3 →
    step (realZ v L T) n < Real.exp w →
    ∀ i, n+1 ≤ i → i ≤ n+k+1 →
    realZ v L T i ≤ Real.exp ((2*w)*k) * realZ v L T (n+k+1) := by
  have hc := increment_pos v (show 0 < 2*D by positivity) hT
  have he := sub_pos.mpr (Real.exp_lt_exp.mpr (show w < 2*w by linarith))
  obtain ⟨K,hK,h⟩ := room hD one_pos hc he k
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop (Real.sqrt (1/T))] with L hl hu n hn hb
  obtain ⟨ha,hh⟩ := h L hl
  have hL := hK.trans hl
  have hl' := zero_lt_one.trans_le hL
  have hs : slow (realZ v L T) (increment v (2*D) T / L^3) (n+k+1) := by
    refine small hv (by positivity) hT (max_le hL hu) ?_
    push_cast at hn ⊢
    linarith
  have hg : step (realZ v L T) n + k*(increment v (2*D) T / L^3) < Real.exp (2*w) := by
    linarith
  exact fun _ hi hi' => prefix_ratios (Tag.partition_pos hv hl' hT) hs
    (by positivity) (by positivity) hg hi hi'

end Bulk.Cove
