module

public import Bulk.YardStrong

/-! # Realizing a confined room as a density on the intermediate positions -/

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


def insideRow (ha : a+1 = (k+1)*(j+1)) (x : Space) (w : Vec Space a) :=
  blocks ha (Fin.cons x w)

def price (ha : a+1 = (k+1)*(j+1)) (L h r : ℝ) (x y : Space) (w : Vec Space a) :=
  if Inside L r x (insideRow ha x w) then LoopBounds.arc L h h y (Fin.cons x w) else 0

@[fun_prop] lemma row_meas (ha : a+1 = (k+1)*(j+1)) (x : Space) :
    Measurable (insideRow ha x) := (blocks_meas ha).comp (by fun_prop)

lemma price_meas (ha : a+1 = (k+1)*(j+1)) (L h r : ℝ) (x y : Space) :
    Measurable (price ha L h r x y) := by
  unfold price
  exact Measurable.ite (inside_meas measurable_const (row_meas ha x) ..) (by fun_prop) measurable_const

lemma one (ha : a+1 = (k+1)*(j+1)) (L h r : ℝ) (x y : Space)
    {F : Paths (k+1) j → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ P, F P ∂room ha L h r x y) =
      ∫⁻ w, price ha L h r x y w * F (insideRow ha x w) ∂Measure.pi fun _ => box L := by
  have hi : MeasurableSet {P : Paths (k+1) j | Inside L r x P} := inside_meas measurable_const measurable_id L r
  have hm := hf.indicator hi
  rw [room,← lintegral_indicator hi,
    free_eq ha L h x y hm,bridge,Canal.start x L
      (show Measurable fun w => LoopBounds.arc L h h y w *
        {P | Inside L r x P}.indicator F (blocks ha w) from
        (show Measurable (LoopBounds.arc (n:=a) L h h y) by fun_prop).mul (hm.comp (blocks_meas ha)))]
  apply lintegral_congr
  intro w
  simp only [price,insideRow,Set.indicator,Set.mem_setOf_eq]
  by_cases hz : Inside L r x (blocks ha (Fin.cons x w)) <;> simp [hz]

def volumeRow (L : ℝ) (a : ℕ) := Measure.pi fun _ : Fin a => box L

instance (L : ℝ) (a : ℕ) : SigmaFinite (volumeRow L a) := by unfold volumeRow;infer_instance

lemma one_map (ha : a+1 = (k+1)*(j+1)) (L h r : ℝ) (x y : Space) :
    room ha L h r x y = Measure.map (insideRow ha x)
      ((volumeRow L a).withDensity (price ha L h r x y)) := by
  ext S hs
  rw [← lintegral_indicator_one hs,← lintegral_indicator_one hs,
    lintegral_map (measurable_one.indicator hs) (row_meas ha x),
    lintegral_withDensity_eq_lintegral_mul _ (price_meas ha L h r x y)
      (show Measurable (fun w => S.indicator (1 : Paths (k+1) j → ℝ≥0∞) (insideRow ha x w)) from
        (measurable_one.indicator hs).comp (row_meas ha x))]
  exact one ha L h r x y (measurable_one.indicator hs)

end Bulk.Depot
