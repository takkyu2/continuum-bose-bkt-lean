module

public import Bulk.EstuaryLinear
public import Bulk.CurrentPlan

/-! # A position tilt on the first point of each leg -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Estuary
open MeasureTheory Metric Filter Topology
open _root_.Finset hiding dens
open scoped ENNReal Nat
open BoseGas2D.Gas (links pairSum links_permCongr pairSum_comp lintegral_comp_relabel lintegral_sum_type)
open Brook
open Shore (dens dens_meas)
variable {S : Type} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {M : S → S → ℝ≥0∞} {E : S → S → ℝ} {F : S → ℝ≥0∞}
    {n j k m i p r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {K H U V : ℝ≥0∞}
open Cove (walk)
open Kernel Limit LoopBounds Half Lagoon
open BoseGas2D.Gas.LoopBounds (blockKernel blockNext)
variable {W : Space → ℝ≥0∞} {v : Space → ℝ≥0∞} {o x y : Space} {L T s t h a b c d ε : ℝ}

abbrev Leg (j : ℕ) := Fin (j+1) → Space

def tilted (L h : ℝ) (W : Space → ℝ≥0∞) (j : ℕ) (X Y : Leg j) :=
  W (X 0) * blockKernel (hop L h) X Y

lemma tilted_meas (L h : ℝ) (hW : Measurable W) (j : ℕ) :
    Measurable (Function.uncurry (tilted L h W j)) :=
  (hW.comp ((measurable_pi_apply 0).comp measurable_fst)).mul (measurable_blockKernel _ _)

def avg (v : Space → ℝ≥0∞) (L h : ℝ) (W : Space → ℝ≥0∞) (m j n : ℕ)
    (D : (Fin n → Leg j) → ℝ≥0∞) :=
  sumMass (cellLegs L j) (tilted L h W j) (legEnergy v L h m) n D

def pin (L s : ℝ) (o : Space) {j : ℕ} (Y : Leg j) := disk L s o (Y 0)

lemma pin_meas (L s : ℝ) (o : Space) (j : ℕ) : Measurable (pin (j:=j) L s o) :=
  inner_meas _ _ measurable_const (measurable_pi_apply 0)

lemma tally_meas (L s : ℝ) (o : Space) (n j : ℕ) :
    Measurable (tally (j:=j) (n:=n) L s o) := by
  unfold tally;fun_prop

lemma pins {X : Fin k → Leg j} (hX : ∀ a i, X a i ∈ ball o (radius s))
    (hk : 0 < k) (L : ℝ) :
    pin L (radius s) o (X ⟨0,hk⟩) = 1 := by
  rw [pin,disk,if_pos]
  have ha := hX ⟨0,hk⟩ 0
  rw [mem_ball,dist_eq_norm] at ha
  exact (Choice.torusNorm_le _ _ 0).trans_lt (by simpa [period_zero] using ha)

lemma walk_le (L h : ℝ) (x y : Space) : walk h x y ≤ hop L h x y := by
  have h₀ := ENNReal.le_tsum (f:=fun u => ENNReal.ofReal (Bulk.heat h (y-x+period L u))) 0
  simpa [walk,hop,pheat,period_zero] using h₀

end Bulk.Estuary
