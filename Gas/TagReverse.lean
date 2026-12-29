module

public import Gas.TagTrace
import BoseGas2D.Gas.LoopBoundsHeat
import BoseGas2D.Gas.UnfoldGrid

/-! # A canonical upper bound for adding a particle -/

public section
open MeasureTheory Equiv
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Tag

open Disk LoopBounds Limit
variable {ρ L T t : ℝ} {n : ℕ}

theorem cell_fiber (L : ℝ) {F : (Fin (n+1) → Plane) → ℝ≥0∞} (hf : Measurable F) :
    ∫⁻ X, F X ∂cellVol L (n+1) =
      ∫⁻ Y, (∫⁻ x in cell L, F (Fin.cons x Y)) ∂cellVol L n := by
  rw [cellVol,cellVol,Unfold.restrict_cell_pi,Unfold.restrict_cell_pi]
  have hm := Unfold.measurePreserving_cons (fun _ : Fin (n+1) => volume.restrict (cell L))
  rw [← hm.lintegral_comp hf]
  exact lintegral_prod_symm _ (hf.comp hm.measurable).aemeasurable

theorem integral_diag (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (n : ℕ) :
    (∑ p : Fin (n+1), ∫⁻ X, diagonal ρ L t p X ∂cellVol L (n+1)) =
      (ENNReal.ofReal (L^2) * pheat L t 0 + n) * ∫⁻ X, symHeat ρ L t X X ∂cellVol L n := by
  have hm : Measurable fun X : Fin n → Plane => symHeat ρ L t X X :=
    measurable_two (measurable_symHeat hρ hL ht) measurable_id measurable_id
  have he (x : Plane) (X : Fin n → Plane) :
      remove (Fin.cons x X : Fin (n+1) → Plane) 0 = X := by
    funext i; simp [tail]
  have h0 : (∫⁻ X, diagonal ρ L t 0 X ∂cellVol L (n+1)) =
      ENNReal.ofReal (L^2) * pheat L t 0 * ∫⁻ X, symHeat ρ L t X X ∂cellVol L n := by
    rw [cell_fiber _ (measurable_diag hρ hL ht _),← lintegral_const_mul _ hm]
    refine lintegral_congr fun X => ?_
    simp_rw [diagonal,he,sub_self]
    rw [setLIntegral_const,Unfold.volume_cell hL]
    ring
  have h1 (i : Fin n) : (∫⁻ X, diagonal ρ L t i.succ X ∂cellVol L (n+1)) =
      ∫⁻ X, symHeat ρ L t X X ∂cellVol L n := by
    rw [cell_fiber _ (measurable_diag hρ hL ht _)]
    refine lintegral_congr fun X => ?_
    simp_rw [diagonal,he,Fin.cons_zero,Fin.cons_succ,pheat_sub_comm L t (X i)]
    rw [lintegral_mul_const _ (by fun_prop),lintegral_cell_pheat hL ht,one_mul]
  rw [Fin.sum_univ_succ,h0,add_mul]
  simp_rw [h1]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem reverse_step (hρ : 1 ≤ ρ) (hL : 1 ≤ L) (hT : 0 < T) (n : ℕ) :
    ((n+1 : ℕ) : ℝ) * (partitionFunction (disk ρ) L T (n+1) 0).re ≤
      (L^2 * (4 * (T+1)) + n) * (partitionFunction (disk ρ) L T n 0).re := by
  have hL0 := one_pos.trans_le hL
  have ht := one_div_pos.mpr hT
  have h := trace_le hρ hL0 ht n
  rw [integral_diag hρ hL0 ht,trace_symHeat hL0 ht,trace_symHeat hL0 ht,
    Nat.factorial_succ,Nat.cast_mul,mul_comm _ (n ! : ℝ≥0∞),mul_assoc,mul_left_comm _
      (n ! : ℝ≥0∞)] at h
  have hn : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hh := (ENNReal.mul_le_mul_iff_right hn (ENNReal.natCast_ne_top _)).mp h
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (partition_pos hρ hL0 hT n).le)).mp
  simp only [partitionFunction_zero (measurable_disk ρ) hL0 hT,Complex.ofReal_re]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_mul (sq_nonneg _)]
  exact hh.trans (mul_le_mul_left (add_le_add_left
    (mul_le_mul_right (heat_bound hL hT le_rfl) _) _) _)

end BoseGas2D.Gas.Tag
