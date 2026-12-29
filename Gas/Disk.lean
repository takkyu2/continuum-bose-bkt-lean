module

public import BoseGas2D.Gas.LegsBasic
public import BoseGas2D.Gas.LoopBoundsBlocks

/-!
# The bounded disk potential and a marked leg

The marginal of any one mesh point of the unnormalised, closed, free leg
is the diagonal heat density times Lebesgue measure on one cell.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

namespace Disk

theorem measurable_disk (ρ : ℝ) : Measurable (disk ρ) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem range_disk (ρ r : ℝ) (hr : 1 < r) : disk ρ r = 0 := if_neg (not_le.mpr hr)

theorem disk_le (ρ r : ℝ) : disk ρ r ≤ ENNReal.ofReal (1 / ρ) := by
  unfold disk; split <;> simp

theorem repulsive {ρ : ℝ} (hρ : 0 < ρ) : IsRepulsive (disk ρ) := by
  refine ⟨measurable_disk ρ, ⟨1, range_disk ρ⟩, ne_of_gt ?_⟩
  refine ((Metric.isOpen_ball (x := (0 : Plane)) (ε := 1)).measure_pos volume
    (Metric.nonempty_ball.mpr (by norm_num))).trans_le
    (measure_mono fun x hx => ?_)
  change disk ρ ‖x‖ ≠ 0
  rw [Metric.mem_ball, dist_zero_right] at hx
  rw [disk, if_pos hx.le]
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))

theorem trunc {ρ : ℝ} (hρ : 1 ≤ ρ) {m : ℕ} (hm : 1 ≤ m) (r : ℝ) :
    min (disk ρ r) (m : ℝ≥0∞) = disk ρ r := by
  refine min_eq_left ((disk_le _ _).trans ?_)
  have h1 : (1 : ℝ≥0∞) ≤ m := by exact_mod_cast hm
  exact (ENNReal.ofReal_le_one.mpr (one_div_le_one_div_of_le (by norm_num) hρ |>.trans
    (by norm_num))).trans h1

theorem energy_stable {ρ : ℝ} (hρ : 1 ≤ ρ) {m : ℕ} (hm : 1 ≤ m) (L : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    energy (disk ρ) L m (ι := ι) = energy (disk ρ) L 1 := by
  funext X
  simp only [energy, trunc hρ hm, trunc hρ (le_refl 1)]

theorem leg_energy_le {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 ≤ h) (L : ℝ) (m : ℕ) {j : ℕ}
    (w w' : Fin (j + 1) → Plane) :
    legEnergy (disk ρ) L h m w w' ≤ (j + 1 : ℝ) * h / ρ := by
  unfold legEnergy
  have aux (r : ℝ) : (min (disk ρ r) (m : ℝ≥0∞)).toReal ≤ 1 / ρ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((min_le_left _ _).trans (disk_le ρ r))).trans_eq (ENNReal.toReal_ofReal (by positivity))
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => aux _) hh).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

open LoopBounds

theorem closed_eq {j : ℕ} (L h : ℝ) (w : Fin (j + 1) → Plane) :
    blockKernel (hop L h) w w = links (hop L h) (finRotate (j + 1)) w := by
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  unfold blockNext
  split_ifs with hi
  · congr 1
    apply Fin.ext
    rw [coe_finRotate]
    simp only [Fin.ext_iff, Fin.val_last]
    split <;> omega
  · have hi' : i = Fin.last j := Fin.ext (by simp; omega)
    rw [hi', finRotate_last]

theorem closed_mass {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (j : ℕ) :
    ∫⁻ w, blockKernel (hop L h) w w ∂cellLegs L j =
      ENNReal.ofReal (L ^ 2) * pheat L (j * h + h) 0 := by
  simp_rw [blockKernel_eq_arc]
  exact lintegral_arc_self hL hh hh j

theorem closed_mark {L h : ℝ} (hL : 0 < L) (hh : 0 < h) {j : ℕ} (i : Fin (j + 1))
    {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, blockKernel (hop L h) w w * f (w i) ∂cellLegs L j =
      pheat L (j * h + h) 0 * ∫⁻ x in cell L, f x := by
  have hrot := lintegral_links_rotate (ν := volume.restrict (cell L)) (hop L h) i
    (fun w => f (w 0))
  simp only [zero_add, ← closed_eq] at hrot
  refine hrot.trans ?_
  simp_rw [blockKernel_eq_arc]
  erw [lintegral_cellLegs L (n := j) (F := fun w => arc L h h (w 0) w * f (w 0))
    (by fun_prop)]
  simp only [Fin.cons_zero]
  rw [← lintegral_const_mul _ hf]
  refine lintegral_congr fun x => ?_
  rw [lintegral_mul_const _ (by fun_prop), lintegral_arc_cons hL hh hh, hop_self]

end Disk
end BoseGas2D.Gas
