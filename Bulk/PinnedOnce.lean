module

public import Bulk.PinnedMass
public import Bulk.TurnExact

/-! # Unfolding one pinned sector of the permutation trace -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pinned

open MeasureTheory Set Classical Block Route Survive Turn
open scoped ENNReal Nat
open Bulk.Cubic (Vertex)
open Cut Limit

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}

lemma once_pinned (D : Event) (hv : Measurable X.v) (hT : 0 < T) (hj : 2*(j+1) ≤ J)
    (hh : X.h = 1/T/((J:ℝ)+1)) (π : Perm (Fin n)) (A : Place n) :
    (∫⁻ B, pchain D X j T J π A B *
        ∫⁻ y, cutDensity X.v X.L X.h X.m j A B y) =
      ∑' u : Images n, ENNReal.ofReal (gridKernel (energy X.v X.L X.m) X.h J A
        (move X.L (⟨π,u⟩ : Move n) A)) * keep D u := by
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
  simp_rw [pchain, ← ENNReal.tsum_mul_right]
  erw [lintegral_tsum fun u => (((hm2 u).const_mul (keep D u)).mul hm1).aemeasurable]
  refine tsum_congr fun u => ?_
  refine Eq.trans (lintegral_congr fun B => mul_assoc (keep D u) _ _) ?_
  refine Eq.trans (lintegral_const_mul _ ((hm2 u).mul hm1)) ?_
  rw [Turn.compose hv hT hj hh,mul_comm]


variable [NeZero X.N] {W : Mix n j} (D : Event)
    (hv : Measurable X.v) (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (W G))

include hv hw

lemma empty (h : Good X H j) (hα : 0 ≤ X.α) (hα' : X.α ≤ 1)
    (hT : 0 < T) (hj : 2*(j+1) ≤ J) (hh : X.h = 1/T/((J:ℝ)+1)) (π : Perm (Fin n)) :
    ptrace D X W T J π ∅ =
      ENNReal.ofReal (weight D X.L (gridKernel (energy X.v X.L X.m) X.h J) π) := by
  have hhN : 0 < X.N := NeZero.pos _
  have hL : 0 < X.L := by unfold Par.L; have := h.side;positivity
  have := isFiniteMeasure_cellVol hL n
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have he := (isFrame_closed hL n π).tsum_lintegral (isDominated_gridKernel hv X.L ht X.m J)
    hL ht (ticket_limit D n) (ticket_nn D)
  have hm (u : Images n) : Measurable fun A : Place n =>
      ENNReal.ofReal (gridKernel (energy X.v X.L X.m) X.h J A (move X.L (⟨π,u⟩ : Move n) A)) :=
    (measurable_ofReal_gridKernel (Unfold.measurable_energy hv X.L X.m) _ _).comp
      (measurable_id.prodMk (measurable_move _ _))
  simp_rw [ptrace,cutFlags_empty h hv hw hα hα',once_pinned D hv hT hj hh,keep_real]
  rw [lintegral_tsum fun u => ((hm u).mul_const _).aemeasurable]
  simp_rw [lintegral_mul_const _ (hm _),hh]
  exact he

end Bulk.Pinned
