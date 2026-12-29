module

public import Bulk.NarrowsProfit

/-! # Point reflection with reduction to the fundamental cell -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fjord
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


open Unfold
open BoseGas2D.Gas.LoopBounds (blocks blockKernel blockNext)
open Inshore (gas mesh)
open Fairway (kernel width)
open Strait (paid)
open Deck (flag)
open Classical
variable {G : Model (Leg j)} {P Q : Leg j} {X' : ι → Leg j} {Y' : Paths n j}
    {x' y' z' : Space} {f g' : Space → ℝ≥0∞}

def index (L : ℝ) (z : Space) := fun i => ⌊z i / L⌋
def reduce (L : ℝ) (z : Space) := z - period L (index L z)

def flip (L : ℝ) (o z : Space) := reduce L (o-z)

lemma flip_meas (L : ℝ) (o : Space) : Measurable (flip L o) := by
  have h : Measurable (index L) := Measurable.of_eval fun _ => by unfold index;fun_prop
  have hp : Measurable (period L) := measurable_of_countable _
  exact (measurable_id.sub (hp.comp h)).comp (measurable_const.sub measurable_id)

lemma reduce_period (hL : 0 < L) {z : Space} (hz : z ∈ cell L) (u : Fin 3 → ℤ) :
    reduce L (z+period L u) = z := by
  have h : index L (z+period L u) = u :=
    (sub_period_mem_cell_iff hL _ _).mp (by rw [add_sub_cancel_right];exact hz)
  rw [reduce,h,add_sub_cancel_right]

lemma cell_flip (hL : 0 < L) (o : Space) (hf : Measurable f) :
    ∫⁻ z, f (flip L o z) ∂box L = ∫⁻ z, f z ∂box L := by
  let F := (cell L).indicator (fun z => f (flip L o z))
  have hm : Measurable F := (hf.comp (flip_meas L o)).indicator (measurableSet_cell L)
  have he : (∫⁻ z, F z) = ∫⁻ z, F (o-z) := by
    rw [← lintegral_add_left_eq_self F o,← lintegral_neg_eq_self (fun z => F (o+z))]
    simp only [sub_eq_add_neg]
  change (∫⁻ z in cell L, f (flip L o z)) = ∫⁻ z in cell L, f z
  rw [← lintegral_indicator (measurableSet_cell L),he,lintegral_plane_eq hL,
    ← lintegral_tsum (f:=fun i z => F (o-(z+period L i))) (fun i =>
      (hm.comp (f:=fun z => o-(z+period L i)) (by fun_prop)).aemeasurable)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_cell L)] with z hz
  have hu (u : Fin 3 → ℤ) : o-(z+period L u) ∈ cell L ↔ index L (o-z) = u := by
    rw [← sub_sub];exact sub_period_mem_cell_iff hL _ _
  rw [tsum_eq_single (index L (o-z))]
  · unfold F
    rw [Set.indicator_of_mem ((hu _).mpr rfl),flip,
      sub_sub_cancel,reduce_period hL hz]
  intro u h
  exact Set.indicator_of_notMem (fun he => h ((hu u).mp he).symm) _

lemma preserved (hL : 0 < L) (o : Space) : MeasurePreserving (flip L o) (box L) (box L) where
  measurable := flip_meas L o
  map_eq := by
    ext s hs
    rw [← lintegral_indicator_one hs,lintegral_map (measurable_one.indicator hs) (flip_meas L o),
      cell_flip hL o (measurable_one.indicator hs),lintegral_indicator_one hs]

end Bulk.Fjord
