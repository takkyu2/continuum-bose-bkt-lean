module

public import Bulk.LocalSuppress
public import Bulk.LocalCompensate
public import Bulk.LocalTilt

/-! # Forcing the occupation of one box from the global penalty -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal


open Removal

variable {L u ρ T H ε : ℝ} {n m k : ℕ} [NeZero k] {v : Space → ℝ≥0∞}

lemma enough (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (hTu : T ≤ u)
    (hρ : 0 < ρ) (hn : ρ * L^3 / 4 ≤ n) (hε : 0 ≤ ε)
    (hcost : ∀ f : (Fin n → Space) → ℝ, IsTrial L (fun _ => Set.univ) f →
      (256*u) * (∫ X in cells (Fin n) L, charge L (ρ*(L/k)^3/8) (H*(ρ*(L/k)^3)) k X * f X ^ 2) ≤
        2⁻¹ * formEnergy L (energy v L m) f)
    (hi : boseRegion L n Set.univ 0 (1/T/2) ≤ ENNReal.ofReal (Real.exp (5 * (ρ*L^3))))
    (hZ : 1 ≤ Real.exp (5 * (u / T * (ρ * L^3))) * fieldTrace v L T m n 0) :
    Real.exp (ε * (u / T * (ρ * (L/k)^3 / 8))) * fieldTrace v L T m n 0 ≤
      fieldTrace v L T m n
        (fun X => 2 * ε * u * (H * (ρ * (L/k)^3)) *
          if ρ * (L/k)^3 / 8 ≤ boxCount L k {0} X then 1 else 0) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have ht : 0 < 1/T := by positivity
  have h := suppression hv hL hT hTu hρ hn hcost hi hZ
  let p := ε / (128 * (k:ℝ)^3)
  let b := H * (ρ * (L/k)^3)
  have hs := compensate hL ht (by unfold p; positivity : 0 ≤ p) (isPotential_energy hv L m n)
    (count_pot hL (ρ * (L/k)^3 / 8) k) (256*u*b) h
  rw [show p * (16 * (u / T * (ρ * L^3))) =
        ε * (u / T * (ρ * (L/k)^3 / 8)) by unfold p; ring,
    show p * (256*u*b) = (2*ε*u*b) / (k:ℝ)^3 by unfold p; ring] at hs
  rw [Insertion.fieldTrace_zero]
  exact hs.trans (one_box hv hL ht m n (k:=k) (2*ε*u*b) (ρ * (L/k)^3 / 8))

end Bulk.Local
