module

public import Bulk.TwistLower

/-! # Vector twist, winding formula and absolute upper bounds for general repulsions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

open Cut

lemma sum_finite (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Space) :
    Summable fun g : Move n => wt v L (1/T) g * projected z g.shift ^ 2 :=
  Summable.of_nonneg_of_le (fun g => mul_nonneg (wt_pos hv L (one_div_pos.mpr hT) g) (sq_nonneg _))
    (fun g => mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (wt_pos hv L (one_div_pos.mpr hT) g)) (moment_sum hv hL hT n z)

theorem stiffness_eq (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Space) :
    stiffness v L T n z = L^2 * T / (2*n) *
      boseMean v L T n (fun _ u => projected z u ^ 2) := by
  change L^2/(2*n) * iteratedDeriv 2 (response v L T n z) 0 = _
  rw [(smooth hv hL hT n z).2.2.2,moment,sum_move (sum_finite hv hL hT n z),boseMean]
  have he (π : Perm (Fin n)) (u : Fin n → Fin 3 → ℤ) :
      wt v L (1/T) ⟨π,u⟩ * projected z u ^ 2 = projected z u ^ 2 * liftTrace v L T π u :=
    mul_comm _ _
  simp only [he]
  ring

theorem directional {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ}
    (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    0 < (partitionFunction v L T n 0).re ∧
    (∀ θ, twistedZ v L T n (WithLp.toLp 2 ![1,0,0]) θ = partitionFunction v L T n θ) ∧
    (∀ z θ, (twistedZ v L T n z θ).im = 0 ∧ 0 < (twistedZ v L T n z θ).re ∧
      0 ≤ -T * Real.log ((twistedZ v L T n z θ).re / (partitionFunction v L T n 0).re) ∧
      -T * Real.log ((twistedZ v L T n z θ).re / (partitionFunction v L T n 0).re) ≤
        n / L^2 * ‖z‖^2 * θ^2) ∧
    ∀ z, stiffness v L T n z = L^2 * T / (2*n) *
        boseMean v L T n (fun _ u => projected z u ^ 2) ∧
      0 ≤ stiffness v L T n z ∧ stiffness v L T n z ≤ ‖z‖^2 :=
  ⟨Tag.partition_pos hv hL hT n,e₁ hv.measurable hL hT n,
    fun z θ => ⟨real hv hL hT n z θ,all_angles hv hL hT n z θ⟩,
    fun z => ⟨stiffness_eq hv hL hT n z,upper hv hL hT n z⟩⟩

end Bulk.Vector
