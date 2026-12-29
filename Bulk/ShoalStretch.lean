module

public import Bulk.ShoalRadial

/-! # Converting local Euclidean costs to a periodic heat kernel -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

def stretch := 80 + 64*multiplier

lemma stretch_pos : 0 < stretch := by have := mult_pos;unfold stretch;positivity

lemma drift_total (ht : 0 < t) (hL : √t ≤ L) (hD : 0 < D) (hs : √t ≤ s)
    (hp : ‖p-o‖ ≤ s) (hq : ‖q-o‖ ≤ s) :
    (∑' u : Fin 3 → ℤ, drift D t o p (q+period L u) * walk t p (q+period L u)) ≤
    ENNReal.ofReal (stretch*s/D) * pheat L t (q-p) := by
  let A := ENNReal.ofReal (2*‖p-o‖/D + 64*√t/D)
  refine le_trans (b:= A * pheat L t (q-p) + ENNReal.ofReal (1/D) * radial L t (q-p)) ?_ ?_
  · rw [pheat,radial,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun u => ?_
    refine (mul_le_mul_left (drift_one hD o p (q+period L u) t) _).trans_eq ?_
    rw [walk,add_sub_right_comm,add_mul,mul_assoc]
  refine le_trans (add_le_add le_rfl (mul_le_mul_right (radial_le ht hL (q-p)) _)) ?_
  rw [← mul_assoc,← add_mul]
  apply mul_le_mul_left
  have hm := mult_pos
  unfold A
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold stretch
  have hq' : ‖q-p‖ ≤ 2*s := by linarith [norm_sub_le_norm_sub_add_norm_sub q o p,norm_sub_rev p o]
  field_simp
  linarith [mul_le_mul_of_nonneg_right hs hm.le,Real.sqrt_nonneg t]

lemma toll_total (ht : 0 < t) (hL : √t ≤ L) (hD : 0 < D) (hs : √t ≤ s)
    (hp : ‖p-o‖ ≤ s) (hq : ‖q-o‖ ≤ s) (b : ℝ≥0∞) :
    (∑' u : Fin 3 → ℤ, toll D t b o p (q+period L u) * walk t p (q+period L u)) ≤
    (1 + b * ENNReal.ofReal (stretch*s/D)) * pheat L t (q-p) := by
  simp only [toll,add_mul,one_mul,mul_assoc,ENNReal.tsum_add,ENNReal.tsum_mul_left]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_right (drift_total ht hL hD hs hp hq) b)
  simp only [walk,add_sub_right_comm,pheat]

end Bulk.Shoal
