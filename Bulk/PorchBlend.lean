module

public import Bulk.PorchSlice

/-! # Comparing a grid event to a positive mixture -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Porch
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Filter Topology Current Shoal Inward Cabin
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T} {O : Fin m → Space} {Y : Paths n j}
    {S : Finset ι} {X : ι → Space}
open BoseGas2D.Gas (pairSum pairSum_comp links lintegral_comp_relabel)
open BoseGas2D.Gas.LoopBounds (lintegral_pi_pi blockKernel blockNext)
open Harbor
open Cove Quay Basin


lemma mix [Fintype ι] (hv : IsRepulsive v) (hL : 0 < L) (T : ℝ)
    {F : Perm (Fin n) → Paths n j → ℝ≥0∞} {G : ι → Perm (Fin n) → Paths n j → ℝ≥0∞}
    {w : ι → ℝ≥0∞} (hg : ∀ i π, Measurable (G i π))
    (hf : ∀ π Y, F π Y ≤ ∑ i, w i * G i π Y) :
    sample hv hL T n j F ≤ ∑ i, w i * sample hv hL T n j (G i) := by
  let M := Harbor.full v L ((1/T)/(j+1)) (cutoff hv hL) (n:=n) (j:=j)
  have hm (i : ι) : Measurable (fun Y => ∑ π, G i π Y * M π Y) :=
    Finset.measurable_sum _ fun π _ => (hg i π).mul (Harbor.full_meas hv.measurable _ _ _ _ _)
  have hw (Y) : (∑ π, F π Y * M π Y) ≤ ∑ i, w i * ∑ π, G i π Y * M π Y := by
    simp_rw [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm (f:=fun i π => w i * G i π Y * M π Y)]
    exact sum_le_sum fun π _ => by rw [← Finset.sum_mul];exact mul_le_mul_left (hf π Y) _
  have he := lintegral_mono (μ:=Measure.pi fun _ => cellLegs L j) hw
  rw [lintegral_finsetSum _ (fun i _ => show Measurable (fun Y => w i * ∑ π, G i π Y * M π Y) from measurable_const.mul (hm i))] at he
  simp_rw [lintegral_const_mul _ (hm _)] at he
  unfold sample Anchor.grid
  refine (mul_le_mul_right he _).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

end Bulk.Porch
