module

public import Bulk.ShoreMask
public import Bulk.UnfoldGrid
public import Bulk.UnfoldFold

/-! # A local event at the first time slice in lifted coordinates -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shore
open MeasureTheory Finset
open scoped ENNReal Nat
variable {Y : ℕ → ℝ → ℝ≥0∞} {Z : ℕ → ℝ≥0∞} {P : ℕ → ℝ}
  {a b t q L r x D ε C T : ℝ} {B n k i m j : ℕ} {v : Space → ℝ≥0∞}
open Filter Topology Limit
open BoseGas2D.Gas (links pairSum)
variable {f : Space → ℝ}

open Unfold

def start (f : Space → ℝ) (w : Fin (j+1) → Space) := f (w 0)

lemma start_meas (hf : Measurable f) (j : ℕ) : Measurable (start (j:=j) f) :=
  hf.comp (measurable_pi_apply 0)

lemma lift_event (hv : Measurable v) {h : ℝ} (hh : 0 < h)
    (hf : Measurable f) (m j n : ℕ) (π : Perm (Fin n)) (u : Fin n → Fin 3 → ℤ) :
    ∫⁻ X in {X : Fin n → Space | ∀ i, X i ∈ cell L},
        ENNReal.ofReal (mask B f a π (gridKernel (energy v L m) h j) X
          fun i => X (π i) + period L (u i)) =
      ∫⁻ w : Fin n → Fin (j + 1) → Space, (∏ i, liftKernel L h (u i) (w i) (w (π i))) *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) w)) *
        gate a (total B (start f) π w) ∂(Measure.pi fun _ => planeLegs L j) := by
  have hm := (measurable_gasWeight hv L h m j n π u).mul
    ((gate_meas a).comp (total_meas (start_meas hf j) B π))
  erw [restrict_cell_pi, lintegral_family_planeLegs L hm]
  refine lintegral_congr fun X => ?_
  have ha (Q : Fin n → Fin j → Space) :
      total B (start f) π (fun i => (Fin.cons (X i) (Q i) : Fin (j+1) → Space)) =
        total B f π X := by simp [total,score,start]
  simp only [mask,Pi.mul_apply,Function.comp_apply,ha,gate]
  split
  · rw [ofReal_gridKernel (Unfold.measurable_energy hv L m) (Unfold.energy_nonneg v L m) hh]
    refine lintegral_congr fun Q => ?_
    rw [mul_one,pairSum_legEnergy,neg_mul]
    simp_rw [liftKernel_eq,Fin.cons_zero]
  · simp

end Bulk.Shore
