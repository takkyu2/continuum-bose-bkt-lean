module

public import Bulk.CabinFrame

/-! # Integrating the time sum before summing over pairs of legs -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cabin
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)


lemma summed {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]
    (F : ι → Ω → ℝ) (hf : ∀ i, Measurable (F i)) (hn : ∀ i w, 0 ≤ F i w)
    (B : ι → ℝ) (hb : ∀ i, 0 ≤ B i)
    (he : ∀ i, (∫⁻ w, ENNReal.ofReal (F i w) ∂μ) ≤ ENNReal.ofReal (B i)) :
    (∫⁻ w, ENNReal.ofReal (∑ i, F i w) ∂μ) ≤ ENNReal.ofReal (∑ i, B i) := by
  have h (w) := ENNReal.ofReal_sum_of_nonneg (s:=univ) (f:=fun i => F i w) (fun i _ => hn i w)
  simp_rw [h]
  rw [lintegral_finsetSum _ (fun i _ => (hf i).ennreal_ofReal),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hb i)]
  exact sum_le_sum fun i _ => he i

lemma leg (ha : a+1 = (k+1)*(j+1)) (hv : Measurable v) (g : Guard v C R)
    (hh : 0 < h) (hl : 2*√(duration h a) < L) (x y : Space) (l : ℕ)
    {i w : Fin (k+1)} (hi : i < w) :
    (∫⁻ P, ENNReal.ofReal (legEnergy v L h l (P i) (P w)) ∂free ha L h x y) ≤
      ENNReal.ofReal (duration h j * tab C (duration h j) (duration h a) * row i w) := by
  let D := tab C (duration h j) (duration h a) * row i w
  have hd : 0 ≤ D := mul_nonneg (tab_pos g.pos (duration_pos hh _) (duration_pos hh _)).le (row_nn _ _)
  let F (u : Fin (j+1)) (P : Paths (k+1) j) := (min (pairValue v L (P i u - P w u)) l).toReal
  have hf (u) : Measurable (F u) := (measurable_pair hv L l).comp (by fun_prop)
  have he := summed (μ:=free ha L h x y) F hf (fun _ _ => ENNReal.toReal_nonneg)
    (fun _ => D) (fun _ => hd) (single ha hv g hh hl x y l hi)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  simp only [legEnergy,ENNReal.ofReal_mul hh.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right he _).trans ?_
  rw [← ENNReal.ofReal_mul hh.le]
  exact le_of_eq (congrArg ENNReal.ofReal (by unfold D duration;ring))

end Bulk.Cabin
