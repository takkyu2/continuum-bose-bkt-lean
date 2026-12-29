module

public import Bulk.LapTrace
public import Bulk.WindEvent

/-! # Passing the mesh bound to the continuum for an arbitrary event -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lap

open MeasureTheory Filter Topology Set Limit Tag
open BoseGas2D.Gas (pairSum part orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T ρ D A : ℝ} {n : ℕ}

theorem obs_le (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {F : Obs n} (hF : UnitBound F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m j : ℕ, ENNReal.ofReal (score L (gridKernel (energy v L m) (1/T/(j+1)) j) F) ≤
      ENNReal.ofReal C * torusPart v L T m j n) :
    boseMean v L T n F ≤ C := by
  have ht := one_div_pos.mpr hT
  rw [score_mean,div_le_iff₀ (partition_pos hv hL hT _),
    partitionFunction_zero hv.measurable hL hT,Complex.ofReal_re,← mass_one]
  refine sub_nonneg.mp (nonneg_of_grid hv.measurable L ht
    (F := fun K => C * mass L K (fun _ => 1) - score L K F)
    (fun _ _ hK hlim => ((tendsto_mass hL ht (fun _ => 1) hK hlim).const_mul _).sub
      (tendsto_score hL ht hF hK hlim)) ?_)
  intro m j r _ _
  apply sub_nonneg.mpr
  have hp : ∀ _ : Perm (Fin n), 0 ≤ (1:ℝ) := fun _ => zero_le_one
  have he := grid_mass hv.measurable hL hT m j hp
  change z v L T m j (fun _ : Perm (Fin n) => 1) = _ at he
  rw [z_const hv.measurable hT, ENNReal.ofReal_one, one_mul] at he
  have hm := mass_nonneg (L:=L) (isDominated_gridKernel hv.measurable L ht m j) hp
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hm)).mp
  rw [ENNReal.ofReal_mul hC,← he]
  exact h m j

open Classical

def occurs (B : ℕ → (Fin 3 → ℤ) → Prop) {n : ℕ} : Winding.Event n :=
  fun π u => ∃ i : Fin n, B (orbit π i).card (∑ j ∈ orbit π i, u j)

theorem prob_le (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (B : ℕ → (Fin 3 → ℤ) → Prop) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m j : ℕ, (∑ k ∈ Finset.range (n+1), circle (planeLegs L j)
       (liftKernel L (1/T/(j+1))) (fun w => if B (k+1) w then 1 else 0) (k+1) *
       torusPart v L T m j (n-k)) ≤ ENNReal.ofReal C * torusPart v L T m j (n+1)) :
    Winding.prob v L T (occurs B (n:=n+1)) ≤ C := by
  let F : Obs (n+1) := fun π u => if occurs B π u then 1 else 0
  have hu : UnitBound F := by intro π u; unfold F; split <;> simp
  refine obs_le hv hL hT hu hC (fun m j => ?_)
  refine (score_le hv.measurable hL hT m j hu
    (fun k w => if B k w then 1 else 0) ?_).trans (h m j)
  intro π u
  unfold F
  split
  · rename_i h'
    obtain ⟨i,hi⟩ := h'
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i => if B (orbit π i).card (vectorSum i π u) then (1:ℝ≥0∞) else 0)
      (fun _ _ => zero_le) (Finset.mem_univ i))
    have he : vectorSum i π u = ∑ j ∈ orbit π i, u j := by
      unfold vectorSum orbit
      rw [Finset.sum_filter]
    simp [he,hi]
  simp

end Bulk.Lap
