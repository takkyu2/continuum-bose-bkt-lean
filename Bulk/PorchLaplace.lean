module

public import Bulk.PorchSlice

/-! # Pass bounded exponential weights to the physical trace -/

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


lemma scale (hv : IsRepulsive v) (hL : 0 < L) (T : ℝ) (j : ℕ)
    (F : Perm (Fin n) → Paths n j → ℝ≥0∞) (x : ℝ) :
    sample hv hL T n j (fun π Y => fac x * F π Y) = fac x * sample hv hL T n j F := by
  unfold sample Anchor.grid
  simp only [mul_assoc,← Finset.mul_sum,lintegral_const_mul' _ _ (fac_fin _)]
  rw [mul_left_comm]

lemma cap_mean (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {F : Vec Space n → ℝ≥0∞} (hf : Measurable F) (h : ∀ P, F P ≤ fac M) :
    Tendsto (fun j => sample hv hL T n j (Quay.lift (fun _ => F))) atTop
      (𝓝 (Pond.mass v L (1/T) F)) := by
  let U := fun _ : Perm (Fin n) => fun P => fac (-M) * F P
  have hh : ∀ π P, U π P ≤ 1 := fun _ P => fac_shift.mp ((h P).trans_eq (mul_one _).symm)
  have ht : Tendsto (fun j => fac M * sample hv hL T n j (Quay.lift U)) atTop
      (𝓝 (fac M * Tide.trace hv hL hT U)) := ENNReal.Tendsto.const_mul
    (Quay.physical hv hL hT (F:=U) (fun _ => measurable_const.mul hf) hh) (Or.inr (fac_fin M))
  have he (j) : fac M * sample hv hL T n j (Quay.lift U) =
      sample hv hL T n j (Quay.lift (fun _ => F)) := by
    rw [← scale]
    simp only [U,Quay.lift,← mul_assoc,fac_mul,add_neg_cancel,fac_zero,one_mul]
    rfl
  have he' : fac M * Tide.trace hv hL hT U = Pond.mass v L (1/T) F := by
    unfold Tide.trace Pond.mass Lagoon.mean
    rw [mul_left_comm,← lintegral_const_mul' _ _ (fac_fin _)]
    refine congrArg (_ * ·) (lintegral_congr fun P => ?_)
    simp only [U,← Finset.mul_sum,Half.heat_bose hv hL (one_div_pos.mpr hT),
      ← mul_assoc,fac_mul,add_neg_cancel,fac_zero,one_mul]
  simp only [he,he'] at ht
  exact ht

end Bulk.Porch
