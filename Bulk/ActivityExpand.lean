-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.SurviveIntegral
public import Bulk.ActivityArms

/-! # Integrated criterion for positive weights on subsets of arms -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Survive

open MeasureTheory Set Unfold
open scoped ENNReal

theorem integrated (K : ℕ) (q : ℝ) (hq : 0 < q)
    {v : Space → ℝ≥0∞} {N n m j : ℕ} {s h r₀ B ε η : ℝ} (hv : IsRepulsive v)
    (hs : ArmScale false v N s h r₀ B ε η m j)
    (hc : Activity.ArmBound (N*s) hv.measurable hs.step.le m s r₀ j K (min q 1 / 3))
    (G : Finset (Fin n)) :
    ∃ U, IsExpansion v (N * s) h m s r₀ K q (j := j) G U := by
  classical
  obtain ⟨U,h1,h2,h3⟩ := integrated_arm_expansion K q hq hv hs hc G
  refine ⟨U, h1, h2, fun c a z hz hsep hcap => ?_⟩
  obtain ⟨h4, h5⟩ := h3 c a z hz hsep (hcap.imp
    (fun H i hi => H i hi _ (Finset.filter_subset _ _) fun i' hi' => (Finset.mem_filter.1 hi').2)
    (fun H i hi => H i hi _ (Finset.filter_subset _ _) fun i' hi' => (Finset.mem_filter.1 hi').2))
  refine ⟨?_, fun D hD PP hPP => ?_⟩
  · rw [← h4]
    exact (lintegral_pi_startLegs (fun i : G => a i) j (f := fun w => inWeight v (N * s) h m s G c z w)
      (measurable_inWeight hv.measurable _ h m s G (c := fun _ => c) measurable_const z
        measurable_id)).symm
  · refine le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) (h5 D hD)
    ext S
    rw [hPP, Finset.mem_filter, Finset.mem_powerset]

end Bulk.Survive
