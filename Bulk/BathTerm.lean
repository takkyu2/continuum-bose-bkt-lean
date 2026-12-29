module

public import Bulk.BathPair
import Bulk.LegsBasic

/-! # Cost retaining the convolution of the heat kernels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bath
open MeasureTheory Set Filter Topology Fugacity
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {k j m n i B : ℕ} {L T h I D x y ε η q z : ℝ}
open BoseGas2D.Gas (links)
open BoseGas2D.Gas.Disk
open BoseGas2D.Gas.LoopBounds (blockKernel)
open Bulk.LoopBounds

def lower (f : ℕ → ℝ) (D I : ℝ) (k : ℕ) := vacuum k * Real.exp (-(k * ((cost f k/2+D)*I)))

lemma lower_pos (f : ℕ → ℝ) (D I : ℝ) (hk : 1 ≤ k) : 0 < lower f D I k := mul_pos (vacuum_pos hk) (Real.exp_pos _)

theorem term (hv : IsRepulsive v) (hL : 0 < L)
    (m j : ℕ) (hk : 1 ≤ k) (hn : (n:ℝ) ≤ D*L^3) :
    ENNReal.ofReal (L ^ 3 * lower (atHeat L) D (strength v) k) * torusPart v L 1 m j n ≤
        Tag.term v L 1 m j n k := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  let h := 1 / (j + 1 : ℝ)
  have hh : 0 < h := by unfold h; positivity
  have ht : (j : ℝ) * h + h = 1 := by
    rw [← add_one_mul]
    unfold h; field_simp
  let M := blockKernel (hop L h) (m := j + 1)
  have hM : Measurable (Function.uncurry M) := measurable_blockKernel _ _
  have hmass : (∫⁻ w, links M (finRotate k) w ∂Measure.pi fun _ => cellLegs L j) =
      ENNReal.ofReal (L ^ 3) * pheat L k 0 := by rw [cycle_mass hL hh hk,ht,mul_one]
  have hfin : (∫⁻ w, links M (finRotate k) w ∂Measure.pi fun _ => cellLegs L j) ≠ ∞ := by
    rw [hmass]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (pheat_ne_top hL hk0 _)
  have hu := strength_nn v
  have hstep := Arc.insert_row hM (measurable_legEnergy hv.measurable L h m j)
    (legEnergy_nonneg _ _ hh.le m) (legEnergy_comm _ _ _ m) hk
    (mul_nonneg (cost_nn L k) hu) (fee L (strength v)) (fee_nn hu L)
    (fun a => (row L _ a).le) (fun c d hcd => Arc.average_of hv hL hh m hk ht c d
      (fee_nn hu L c d) (charged hv hL hh ht hcd))
    hfin (b := (j * h + h) * strength v / L ^ 3) (by positivity)
    (cycle_average hv hL hh m hk) n
  rw [hmass,ht,one_mul] at hstep
  unfold torusPart Tag.term
  rw [div_one,legKernel_eq_blockKernel hL hh]
  refine le_trans ?_ hstep
  have hz := vacuum_pos hk
  rw [lower,← mul_assoc,ENNReal.ofReal_mul (by positivity : 0 ≤ L^3*vacuum k),
    ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (mul_le_mul' (mul_le_mul_right (Arc.heat_below L k) _)
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))) _
  rw [neg_le_neg_iff]
  calc
    _ ≤ 2⁻¹*(k*(cost (atHeat L) k*strength v)) + k*(D*L^3)*(strength v/L^3) :=
      add_le_add le_rfl (by gcongr)
    _ = _ := by field_simp

end Bulk.Bath
