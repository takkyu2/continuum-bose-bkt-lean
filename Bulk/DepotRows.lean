module

public import Bulk.DepotOne

/-! # Integrating all the unobserved times simultaneously -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Depot
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
open Estuary Yard Basin
open Cove (Vec)
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim)
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_pi_pi)


lemma price_fin (F : Fit ha v C R L h r s A H) (x y : Space) :
    (∫⁻ w, price ha L h r x y w ∂volumeRow L a) ≠ ∞ := by
  have hi := F.finite x y
  have he := one ha L h r x y (F:=fun _ => 1) measurable_const
  simp only [lintegral_one,mul_one] at he
  change (∫⁻ w, price ha L h r x y w ∂Measure.pi fun _ => box L) ≠ ∞
  rw [← he]; exact measure_ne_top _ _

variable [Fintype ι]

def group (ha : a+1 = (k+1)*(j+1)) (X : ι → Space) (Q : ι → Vec Space a) :=
  fun i => insideRow ha (X i) (Q i)

lemma group_meas (ha : a+1 = (k+1)*(j+1)) (X : ι → Space) :
    Measurable (group ha X) :=
  measurable_pi_iff.mpr fun i => (row_meas ha _).comp (measurable_pi_apply i)

lemma all (F : Fit ha v C R L h r s A H) (X Y : ι → Space)
    {f : (ι → Paths (k+1) j) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ P, f P ∂Measure.pi fun i => room ha L h r (X i) (Y i)) =
      ∫⁻ Q, (∏ i, price ha L h r (X i) (Y i) (Q i)) * f (group ha X Q)
        ∂Measure.pi fun _ => volumeRow L a := by
  let μ := fun i => (volumeRow L a).withDensity (price ha L h r (X i) (Y i))
  letI : ∀ i, IsFiniteMeasure (μ i) := fun _ => isFiniteMeasure_withDensity (price_fin F _ _)
  have he : (Measure.pi fun i => room ha L h r (X i) (Y i)) = (Measure.pi μ).map (group ha X) := by
    simp_rw [one_map]
    exact (Measure.pi_map_pi (f:=fun i => insideRow ha (X i))
      (μ:=μ) (fun i => (row_meas ha _).aemeasurable)).symm
  have hp := ArmExpansion.pi_withDensity (fun _ : ι => volumeRow L a)
    (fun i => price_meas ha L h r (X i) (Y i)) (fun i => price_fin F _ _)
  rw [he,lintegral_map hf (group_meas ..)]
  unfold μ
  rw [hp]
  have hm : Measurable fun w : ι → Vec Space a => ∏ i, price ha L h r (X i) (Y i) (w i) :=
    Finset.measurable_fun_prod univ fun i _ =>
      (price_meas ha L h r (X i) (Y i)).comp (measurable_pi_apply i)
  exact lintegral_withDensity_eq_lintegral_mul _ hm
    (show Measurable (fun w => f (group ha X w)) from hf.comp (group_meas ..))

end Bulk.Depot
