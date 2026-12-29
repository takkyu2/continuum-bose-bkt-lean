module

public import Bulk.PorchLaplace
public import Bulk.PorchShare

/-! # The tilted slice and its continuum partition function -/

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


def tilt (L R α : ℝ) (O : Fin m → Space) (P : Vec Space n) := fac (α*population L R O P)

lemma tilt_meas (L R α : ℝ) (O : Fin m → Space) (n : ℕ) :
    Measurable (tilt L R α O (n:=n)) := by
  have h : Measurable (population L R O (n:=n)) :=
    Finset.measurable_sum _ fun i _ => (Marsh.field_meas L R O).comp (measurable_pi_apply i)
  unfold tilt fac;fun_prop

lemma tilt_cap (ho : Cane.Separated L R O) (hr : 0 < R) (ha : 0 ≤ α) (P : Vec Space n) :
    tilt L R α O P ≤ fac (α*(n*2)) := by
  rw [tilt,fac_le]
  apply mul_le_mul_of_nonneg_left _ ha
  have hh (i : Fin n) : Cane.field L R O (P i) ≤ 2 := by
    have h := ENNReal.toReal_mono (by norm_num) (Cane.cloud_le ho hr (P i))
    simpa [Cane.field] using h
  simpa [population] using sum_le_sum (s:=univ) (fun i _ => hh i)

lemma laplace_lim (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (ho : Cane.Separated L R O) (hr : 0 < R) (ha : 0 ≤ α) (n : ℕ) :
    Tendsto (fun j => sample hv hL T n j (Quay.lift (fun _ => tilt L R α O))) atTop
      (𝓝 (Current.laplace v L T α (Cane.field L R O) n)) :=
  cap_mean hv hL hT (tilt_meas _ _ _ _ _) (tilt_cap ho hr ha)

end Bulk.Porch
