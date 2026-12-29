module

public import Bulk.EstuaryEmbed

/-! # Environment comparison after paying the confinement cost -/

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
open Kernel Limit LoopBounds Half Lagoon
open BoseGas2D.Gas.LoopBounds (blockKernel blockNext)
variable {W : Space → ℝ≥0∞} {v : Space → ℝ≥0∞} {o x y : Space} {L T s t h a b c d ε : ℝ}

lemma test_insert [NeZero k] (w : Setup v L T s h o p r j k)
    (hw : ∀ x, 1 ≤ ENNReal.ofReal (Real.exp a)*W x)
    (hb : 0 ≤ b) (hb' : 2⁻¹ * (k * (1/T * bill s T v k)) ≤ b)
    (hi : 0 < i) (he : k*r = i*p) (m : ℕ) (Y : Fin n → Leg j) :
    ENNReal.ofReal b ≤
      ((k:ℝ≥0∞) * ENNReal.ofReal (Brook.rate s v)) * (ENNReal.ofReal h * tally L s o Y) +
      ((ENNReal.ofReal G^2)^i * ENNReal.ofReal (Real.exp (2*b+k*a))) *
        contribution (cellLegs L j) (tilted L h W j) (legEnergy v L h m) (pin L (radius s) o) k Y := by
  have hz := w.fit.floor o hi
  rw [← he] at hz
  let Z := zed (path o s h) (k*r)
  have hz₀ : Z ≠ 0 := by
    intro hZ
    change 1 ≤ _ * Z at hz
    rw [hZ,mul_zero] at hz;exact one_ne_zero (le_antisymm hz zero_le)
  have hzf : Z ≠ ∞ := path_fin o s w.fit.step _ (by have := w.long;have := w.fit.steps;omega)
  apply (ENNReal.mul_le_mul_iff_right hz₀ hzf).mp
  refine (w.insert m hb hb' Y).trans ?_
  rw [mul_add Z]
  refine add_le_add (le_of_eq ?_) ?_
  · ring
  have hh := contribute (v:=v) (k:=k) w.cell hw h m Y
  refine (mul_le_mul_right hh _).trans ?_
  rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine (le_mul_of_one_le_left' hz).trans_eq ?_
  unfold Z
  ring

theorem combined (w : Setup v L T s h o p r j k)
    (hW : Measurable W) (hw : ∀ x, 1 ≤ ENNReal.ofReal (Real.exp a)*W x)
    (hb : 0 ≤ b) (hb' : 2⁻¹ * (k * (1/T * bill s T v k)) ≤ b)
    (hi : 0 < i) (he : k*r = i*p) (m n : ℕ) :
    ENNReal.ofReal b * avg v L h W m j n (fun _ => 1) ≤
      ((k:ℝ≥0∞) * ENNReal.ofReal (Brook.rate s v)) *
        avg v L h W m j n (fun Y => ENNReal.ofReal h * tally L s o Y) +
      ((ENNReal.ofReal G^2)^i * ENNReal.ofReal (Real.exp (2*b+k*a))) *
        avg v L h W m j (n+k) (count (pin L (radius s) o)) := by
  letI : NeZero k := ⟨w.size.ne'⟩
  exact Estuary.compare (tilted_meas L h hW j) (measurable_legEnergy w.valid.measurable L h m j)
    (legEnergy_comm _ _ _ _) (pin_meas _ _ _ _) ((tally_meas _ _ _ _ _).const_mul _)
    (test_insert w hw hb hb' hi he m)

end Bulk.Estuary
