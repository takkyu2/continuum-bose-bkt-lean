module

public import Bulk.TurnChain

/-! # Closing the permutation-specific cut by the semigroup identity -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}
open Cut Limit


lemma compose (hv : Measurable X.v) (hT : 0 < T) (hj : 2*(j+1) ≤ J)
    (hh : X.h = 1/T/((J:ℝ)+1)) (A C : Place n) :
    (∫⁻ B, armsKernel X.v X.L T X.m J (J+1-2*(j+1)) B C *
        ∫⁻ y, cutDensity X.v X.L X.h X.m j A B y) =
      ENNReal.ofReal (gridKernel (energy X.v X.L X.m) X.h J A C) := by
  have hp : 0 < X.h := by rw [hh];positivity
  have hm := Unfold.measurable_energy (ι := Fin n) hv X.L X.m
  have hu := Unfold.energy_nonneg (ι := Fin n) X.v X.L X.m
  have hc := gridKernel_comp hm hu hp (J + 1 - 2*(j+1) - 1) (j+j+1) A C
  rw [show j+j+1+(J+1-2*(j+1)-1)+1 = J by omega] at hc
  rw [hc]
  refine lintegral_congr fun B => ?_
  rw [gridKernel_comp hm hu hp j j A B,mul_comm,armsKernel,← hh]
  rfl

lemma once (hv : Measurable X.v) (hT : 0 < T) (hj : 2*(j+1) ≤ J)
    (hh : X.h = 1/T/((J:ℝ)+1)) (π : Perm (Fin n)) (A : Place n) :
    (∫⁻ B, chain X j T J π A B *
        ∫⁻ y, cutDensity X.v X.L X.h X.m j A B y) =
      ∑' u : Images n, ENNReal.ofReal (gridKernel (energy X.v X.L X.m) X.h J A
        (move X.L (⟨π,u⟩ : Move n) A)) := by
  have hm := Unfold.measurable_energy (ι := Fin n) hv X.L X.m
  have hh1 : Measurable fun t : Place n × Place n =>
      cutDensity X.v X.L X.h X.m j A t.1 t.2 :=
    ((measurable_ofReal_gridKernel hm _ _).comp (measurable_const.prodMk measurable_snd)).mul
      ((measurable_ofReal_gridKernel hm _ _).comp (measurable_snd.prodMk measurable_fst))
  have hm1 : Measurable fun B : Place n => ∫⁻ y, cutDensity X.v X.L X.h X.m j A B y :=
    hh1.lintegral_prod_right'
  have hm2 (u : Images n) : Measurable fun B : Place n =>
      armsKernel X.v X.L T X.m J (J+1-2*(j+1)) B (move X.L (⟨π,u⟩ : Move n) A) :=
    (measurable_ofReal_gridKernel hm _ _).comp (measurable_id.prodMk measurable_const)
  simp_rw [chain, ← ENNReal.tsum_mul_right]
  erw [lintegral_tsum fun u => ((hm2 u).mul hm1).aemeasurable]
  exact tsum_congr fun u => compose hv hT hj hh A _

end Bulk.Turn
