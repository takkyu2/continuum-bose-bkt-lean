module

public import Bulk.ShoalMove

/-! # First moment on a bridge, at one time and on a window -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

def drift (D t : ℝ) (o p q : Space) :=
  charge D o p + charge D o q + ENNReal.ofReal (64*√t/D)

lemma drift_fin (D t : ℝ) (o p q : Space) : drift D t o p q ≠ ∞ := by
  unfold drift charge
  finiteness

lemma center_bound (hs : 0 < s) (ht : 0 < t) (o p q : Space) :
    ‖center s t p q-o‖ ≤ (t*‖p-o‖+s*‖q-o‖)/(s+t) := by
  have he : center s t p q-o = (s+t)⁻¹ • (t • (p-o)+s • (q-o)) := by
    rw [center,smul_sub,smul_sub,← add_sub_add_comm,← add_smul,add_comm t s,
      smul_sub,inv_smul_smul₀ (by positivity)]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq ?_) (by positivity)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht,abs_of_pos hs]

lemma at_slice (hh : 0 < h) (hD : 0 < D) (hi : Interior h I) {r : Fin j} (hr : r ∈ I)
    (o p q : Space) :
    slice h p q r (charge D o) ≤ walk (duration h j) p q * drift D (duration h j) o p q := by
  have hs := start_pos hh r
  have ht := finish_pos hh r
  rw [slice_eq hh p q r (charge_meas D o)]
  refine mul_le_mul_right ((first_moment (spread_pos hs ht) hD _ _).trans ?_) _
  refine add_le_add ?_ (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hD.le))
  · unfold charge
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_div]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      ((center_bound hs ht o p q).trans ?_) hD.le)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg ht.le (norm_nonneg (q-o)),mul_nonneg hs.le (norm_nonneg (p-o))]
  · nlinarith [Real.sqrt_le_sqrt (hi.width hh hr).2,Real.sqrt_nonneg (duration h j)]

end Bulk.Shoal
