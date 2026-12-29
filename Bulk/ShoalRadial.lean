module

public import Bulk.ShoalWind
public import Bulk.ShoalGrow

/-! # First moment after summing all winding sectors -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

def radial (L t : ℝ) (y : Space) :=
  ∑' u : Fin 3 → ℤ, ENNReal.ofReal ‖y+period L u‖ *
    ENNReal.ofReal (Bulk.heat t (y+period L u))

lemma radial_le (ht : 0 < t) (hL : √t ≤ L) (q : Space) :
    radial L t q ≤ ENNReal.ofReal (2*‖q‖ + 64*√t*multiplier) * pheat L t q := by
  have hp := mult_pos
  have hf : 0 ≤ factor t q := (Real.exp_pos _).le
  have hb : radial L t q ≤ ENNReal.ofReal (2*‖q‖) * pheat L t q +
      ENNReal.ofReal (64*√t * factor t q) * pheat L (4*t) q := by
    rw [radial,pheat,pheat,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun u => ?_
    have h₁ := Unfold.heat_nonneg ht (q+period L u)
    have h₂ := Unfold.heat_nonneg (show 0 < 4*t by positivity) (q+period L u)
    rw [← ENNReal.ofReal_mul (norm_nonneg _),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (first_tail ht _ _)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),add_mul,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 64*√t),mul_assoc (ENNReal.ofReal (64*√t))]
  refine hb.trans (add_le_add le_rfl ?_)
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 64*√t),mul_assoc]
  exact mul_le_mul_right (free_comp ht hL q) _

lemma drift_one (hD : 0 < D) (o p q : Space) (t : ℝ) :
    drift D t o p q ≤ ENNReal.ofReal (2*‖p-o‖/D + 64*√t/D) +
      ENNReal.ofReal (1/D) * ENNReal.ofReal ‖q-p‖ := by
  unfold drift charge
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  field_simp
  linarith [norm_sub_le_norm_sub_add_norm_sub q p o]

end Bulk.Shoal
