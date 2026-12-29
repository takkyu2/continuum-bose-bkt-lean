module

public import Bulk.SurfsideHalves

/-! # Product tests on the two subbridges with a mark at the cut -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surfside
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds Half
open Filter Topology Littoral
open Basin (fac fac_mul fac_pos fac_le fac_zero fac_fin fac_shift)
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum orbit measurable_links pairSum_nonneg)
open BoseGas2D.Gas.LoopBounds (blockKernel)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : Space → ℝ≥0∞} {L T β t s h d b x R A H c δ θ C ε α η K I B D M u : ℝ}
    {n m j k r l a p q i N : ℕ} {O : Fin m → Space} {y z o : Space} {U V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hh : 0 < h} {hT : 0 < T}
    {Y : Paths n j} {π : Perm (Fin n)} {g w : Leg j → ℝ} {X : ι → Leg j}


open Inward (duration phase duration_pos phase_nn phase_le)
open Canal (bridge pinned)
open Function (update)
variable {a₀ i₀ b₀ : Fin n} {P Q : Leg j} {F : Paths n j → ℝ≥0∞}

open Inward (Guard potential potential_meas swap)
open Cabin (cap crest crest_pos short_phase reach portion portion_pos)
open Inshore
variable {S S' : Finset ι} {P₀ P₁ P₂ : ι → Space} {x₀ x₁ x₂ : Space}

open BoseGas2D.Gas.LoopBounds (blocks blockNext)
open BoseGas2D.Gas (lintegral_comp_relabel lintegral_sum_type)

def pivot (ha : a+1 = 2*(j+1)) := Cabin.index (k:=1) ha 1 0

lemma span (ha : a+1 = 2*(j+1)) (h : ℝ) : duration h a = 2*duration h j := by
  rw [Cabin.total (k:=1) ha];norm_num

lemma bridge_meas {f : Leg j → ℝ≥0∞} (hf : Measurable f) (L h : ℝ) (x : Space) :
    Measurable fun y => bridge L h x y f := by
  have hm : Measurable (fun z : Space × Leg j => LoopBounds.arc L h h z.1 z.2 * f z.2) :=
    (measurable_arc L h h measurable_fst measurable_snd).mul (hf.comp measurable_snd)
  exact hm.lintegral_prod_right'

lemma sever (ha : a+1 = 2*(j+1)) {f g : Leg j → ℝ≥0∞}
    {W : Space → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hw : Measurable W)
    (L h : ℝ) (x y : Space) :
    bridge L h x y (fun P => W (P (pivot ha)) * (f (blocks ha P 0) * g (blocks ha P 1))) =
      ∫⁻ z in cell L, W z * (bridge L h x z f * bridge L h z y g) := by
  let F (P Q : Leg j) := (LoopBounds.arc L h h (Q 0) P * LoopBounds.arc L h h y Q) *
    (W (Q 0) * (f P * g Q))
  have hm : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F
    exact ((measurable_arc L h h (by fun_prop) measurable_fst).mul
      ((arc_meas L h y j).comp measurable_snd)).mul
      ((hw.comp (by fun_prop)).mul ((hf.comp measurable_fst).mul (hg.comp measurable_snd)))
  simp_rw [bridge,two ha]
  refine (divide ha L x hm).trans (lintegral_congr fun z => ?_)
  have hm' : Measurable fun Q => ∫⁻ P, F P Q ∂pinned x L j := hm.lintegral_prod_left'
  have h₀ : Measurable fun w : Fin j → Space =>
      LoopBounds.arc L h h y (Fin.cons z w : Leg j) * g (Fin.cons z w) :=
      ((arc_meas L h y j).mul hg).comp (f:=fun w : Fin j → Space => (Fin.cons z w : Leg j))
        (by fun_prop)
  erw [Canal.start _ _ hm',Canal.start z L ((arc_meas L h y j).mul hg),
    ← lintegral_const_mul _ h₀,← lintegral_const_mul _ (measurable_const.mul h₀)]
  refine lintegral_congr fun w => ?_
  simp only [Pi.mul_apply]
  erw [← lintegral_mul_const _ ((arc_meas L h z j).mul hf),
    ← lintegral_const_mul _ (((arc_meas L h z j).mul hf).mul measurable_const)]
  refine lintegral_congr fun P => ?_
  simp only [F,Fin.cons_zero,Pi.mul_apply]
  ring

end Bulk.Surfside
