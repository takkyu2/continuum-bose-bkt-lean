module

public import Bulk.Pair
public import Bulk.LoopBoundsBlocks
import Bulk.LegsBasic
import Gas.Insert

/-!
# Adding a particle for an even interaction in three dimensions

Uniform in the mesh, the height truncation, and the paths of the old
particles. The probability density of a marked free leg is exactly
constant. Summing the interaction over time therefore costs no power of
the number of time steps.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Bulk
open BoseGas2D.Gas BoseGas2D.Gas.LoopBounds
open BoseGas2D.Gas.Disk (insert_one)
variable {v : Space → ℝ≥0∞}
open Bulk.LoopBounds

theorem closed_eq {j : ℕ} (L h : ℝ) (w : Fin (j + 1) → Space) :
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
      ENNReal.ofReal (L ^ 3) * pheat L (j * h + h) 0 := by
  simp_rw [blockKernel_eq_arc]
  exact lintegral_arc_self hL hh hh j

theorem closed_mark {L h : ℝ} (hL : 0 < L) (hh : 0 < h) {j : ℕ} (i : Fin (j + 1))
    {f : Space → ℝ≥0∞} (hf : Measurable f) :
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

theorem interaction_average (hv : IsRepulsive v) {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    (m : ℕ) {j : ℕ} (y : Fin (j + 1) → Space) :
    ∫⁻ w, blockKernel (hop L h) w w * ENNReal.ofReal (legEnergy v L h m w y)
      ∂cellLegs L j ≤
      (∫⁻ w, blockKernel (hop L h) w w ∂cellLegs L j) *
        ENNReal.ofReal ((j * h + h) * strength v / L ^ 3) := by
  let D := fun w : Fin (j + 1) → Space => blockKernel (hop L h) w w
  let I := fun i (x : Space) => pairValue v L (x-y i)
  let a := ENNReal.ofReal h
  have hu := strength_nn v
  have hp (i : Fin (j + 1)) : Measurable (I i) :=
    (measurable_pairValue hv.measurable L).comp (by fun_prop)
  have hD : Measurable D := (measurable_blockKernel L h (n := j)).comp
    (f := fun w => (w, w)) (measurable_id.prodMk measurable_id)
  have hI : ∀ i, Measurable fun w : Fin (j + 1) → Space => D w * I i (w i) :=
    fun i => hD.mul ((hp i).comp (measurable_pi_apply i))
  have hpt (w : Fin (j + 1) → Space) :
      D w * ENNReal.ofReal (legEnergy v L h m w y) ≤
        ∑ i, a * (D w * I i (w i)) := by
    rw [legEnergy, ENNReal.ofReal_mul hh.le, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => ENNReal.toReal_nonneg), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hfin : min (pairValue v L (w i - y i)) (m : ℝ≥0∞) ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top _))
    rw [ENNReal.ofReal_toReal hfin]
    refine (mul_le_mul_right (mul_le_mul_right (min_le_left _ _) _) _).trans_eq ?_
    exact mul_left_comm _ _ _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum _ fun i _ => (hI i).const_mul a, closed_mass hL hh]
  refine (Finset.sum_le_sum (g := fun _ => a * (pheat L (j * h + h) 0 *
    ENNReal.ofReal (strength v))) fun i _ => ?_).trans_eq ?_
  · rw [lintegral_const_mul _ (hI i)]
    unfold D
    rw [closed_mark hL hh i (hp i),pair_integral hv hL]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let q := pheat L (j * h + h) 0
  calc
    _ = q * (↑(j + 1 : ℕ) * a * ENNReal.ofReal (strength v)) := by unfold q; ring
    _ = q * (ENNReal.ofReal (L ^ 3) *
        ENNReal.ofReal ((j * h + h) * strength v / L ^ 3)) := by
      congr 1
      unfold a
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      field_simp
    _ = _ := by unfold q; ring

theorem cost_pos {ρ T R : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (hR : 0 < R) :
    0 < insertionCost v ρ T R := by unfold insertionCost; positivity

theorem ratio_one (hv : IsRepulsive v) {ρ L T R : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hT : 0 < T) (hR : 0 < R)
    (m j n : ℕ) (hn : ((n + 1 : ℕ) : ℝ) ≤ R * ρ * L ^ 3) :
    torusPart v L T m j n ≤
      ENNReal.ofReal (insertionCost v ρ T R) * torusPart v L T m j (n + 1) := by
  let h := 1 / T / (j + 1 : ℝ)
  have hh : 0 < h := by unfold h; positivity
  have ht : (j : ℝ) * h + h = 1 / T := by
    rw [← add_one_mul]
    unfold h; field_simp
  let M := blockKernel (hop L h) (m := j + 1)
  have hM : Measurable (Function.uncurry M) := measurable_blockKernel _ _
  have hmass : (∫⁻ w, M w w ∂cellLegs L j) = ENNReal.ofReal (L ^ 3) * pheat L (1 / T) 0 := by
    rw [closed_mass hL hh, ht]
  have hfin : (∫⁻ w, M w w ∂cellLegs L j) ≠ ∞ := by
    rw [hmass]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (pheat_ne_top hL (by positivity) _)
  have hu := strength_nn v
  have hstep := insert_one hM (measurable_legEnergy hv.measurable L h m j)
    (legEnergy_nonneg _ _ hh.le m) (legEnergy_comm _ _ _ m)
    hfin (b := (j * h + h) * strength v / L ^ 3) (by positivity)
    (interaction_average hv hL hh m) n
  rw [hmass, ht] at hstep
  let c := (L ^ 3 * (4 * Real.pi * (1 / T)) ^ (-(3/2:ℝ))) * Real.exp (-(R * ρ * strength v / T))
  have hc : 0 < c := by unfold c; positivity
  have hcoeff : ENNReal.ofReal c ≤ ENNReal.ofReal (L ^ 3) * pheat L (1 / T) 0 *
      ENNReal.ofReal (Real.exp (-(n * (1 / T * strength v / L ^ 3)))) := by
    have hn' : (n : ℝ) ≤ R * ρ * L ^ 3 := by push_cast at hn; linarith
    unfold c
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (mul_le_mul_right le_pheat_zero _) (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.exp_le_exp, neg_le_neg_iff]
    refine (mul_le_mul_of_nonneg_right hn' (by positivity)).trans_eq ?_
    field_simp
  have he : c * insertionCost v ρ T R = R * ρ * L ^ 3 := by
    unfold c insertionCost
    rw [Real.exp_neg,Real.rpow_neg (by positivity)]
    field_simp
  unfold torusPart
  rw [legKernel_eq_blockKernel hL hh]
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne'
    ENNReal.ofReal_ne_top).mp
  refine ((mul_le_mul_left hcoeff _).trans hstep).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, he, ← ENNReal.ofReal_natCast]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hn) _

theorem ratio_many (hv : IsRepulsive v) {ρ L T R : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hT : 0 < T) (hR : 0 < R)
    (m j N : ℕ) (hn : (N : ℝ) ≤ R * ρ * L ^ 3) (k : ℕ) (hk : k ≤ N) :
    torusPart v L T m j (N - k) ≤
      ENNReal.ofReal (insertionCost v ρ T R ^ k) * torusPart v L T m j N := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : N - (k + 1) + 1 = N - k := by omega
    have hn' : ((N - (k + 1) + 1 : ℕ) : ℝ) ≤ R * ρ * L ^ 3 :=
      le_trans (Nat.cast_le.mpr (by omega)) hn
    have h := ratio_one hv hρ hL hT hR m j _ hn'
    rw [he] at h
    rw [pow_succ', ENNReal.ofReal_mul (cost_pos (v := v) hρ hT hR).le, mul_assoc]
    exact h.trans (mul_le_mul_right (ih (by omega)) _)

end Bulk
