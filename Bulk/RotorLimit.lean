module

public import Bulk.RotorRound

/-! # Convergence of the one-sided approximation and exhaustion of the integer lattice -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open Filter Topology

lemma approx_tends {x : ℝ} (h : 0 ≤ x) :
    Tendsto (fun n => approx n x) atTop (𝓝 x) := by
  have hz : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n : ℕ => x + 1/((n:ℝ)+1)) atTop (𝓝 x) by
      simpa using hz.const_add x) (fun n => approx_lo n x) (fun n => approx_hi n h)

lemma exhaust : ∃ S : ℕ → Finset Wind, ∀ w, ∀ᶠ n in atTop, w ∈ S n := by
  obtain ⟨e,he⟩ := exists_surjective_nat Wind
  refine ⟨fun n => (Finset.range n).image e,fun w => ?_⟩
  obtain ⟨i,rfl⟩ := he w
  filter_upwards [eventually_gt_atTop i] with n hn
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)

end Bulk.Roll
