module

public import Bulk.InletFold

/-! # Weighted traces on the covering space with freely prescribed marks -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inlet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Estuary
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}
open Cut
open BoseGas2D.Gas (links)

def panel (L : ℝ) (π : Perm (Fin n)) (G : Vec Space n → Vec Space n → ℝ≥0∞) :=
  ∑' u : Fin n → Fin 3 → ℤ, ∫⁻ P, G P (fun i => P (π i) + period L (u i))
    ∂Measure.pi fun _ => box L

def peak (v : Space → ℝ≥0∞) (L h : ℝ) (W : Space → ℝ≥0∞)
    (m : ℕ) (π : Perm (Fin n)) (F : Paths n j → ℝ≥0∞) :=
  ∫⁻ Y, Shore.dens (tilted L h W j) (legEnergy v L h m) π Y * F Y
    ∂Measure.pi fun _ => cellLegs L j

lemma project (hv : Measurable v) (hL : 0 < L) (hh : 0 < h)
    (hW : Measurable W) (hp : Periodic L W)
    {F : Paths n j → ℝ≥0∞} (hf : Measurable F) (hs : Stable L F)
    (m : ℕ) (π : Perm (Fin n)) :
    peak v L h W m π F = panel L π
      (fun P Q => factors W P * pathInt (energy v L m) h j P Q F) := by
  let G := fun Y : Paths n j => factors W (atTime Y 0) * F Y
  have hg : Measurable G := ((factors_meas hW).comp (time_meas _ _)).mul hf
  have ht : Stable L G := by
    intro w a
    have he (u : Fin 3 → ℤ) (x : Space) := hp u x
    simp only [G,hs w a,factors,atTime,he]
  have he := fold hv hL hh hg ht m π
  rw [legKernel_eq_blockKernel hL hh] at he
  refine Eq.trans (b:=_) ?_ (he.symm.trans ?_)
  · unfold peak
    refine lintegral_congr fun Y => ?_
    simp only [Shore.dens,links,tilted,Finset.prod_mul_distrib,G,factors,atTime]
    ring
  unfold Shore.dens
  simp_rw [links_tsum_eq,mul_one,← ENNReal.tsum_mul_right]
  erw [lintegral_tsum fun u => ((Unfold.measurable_gasWeight hv L h m j n π u).mul hg).aemeasurable]
  refine tsum_congr fun u => ?_
  simp only [Pi.mul_apply]
  rw [lintegral_legs_eq hv m j n π u hg,Unfold.restrict_cell_pi]
  refine lintegral_congr fun P => ?_
  have hu := ((measurable_pathWeight (measurable_energy hv L m) h j
    (fun i => P (π i) + period L (u i))).comp (measurable_consPath_right P)).mul
      (hf.comp (measurable_consPath_right P))
  unfold pathInt
  erw [← lintegral_const_mul _ hu]
  simp only [Pi.mul_apply,Function.comp_apply]
  refine lintegral_congr fun Z => ?_
  rw [mul_left_comm]
  rfl

end Bulk.Inlet
