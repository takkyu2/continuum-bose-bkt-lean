module

public import Bulk.ShoalGrow

/-! # Absorbing the displacement error by enlarging the observation radius -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

lemma radius (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {s x : ℝ}, 0 < s → 0 ≤ x → a*x ≤ 1 →
    (1 + ENNReal.ofReal (b*x) * ENNReal.ofReal (c*s/(K*s))) *
      ENNReal.ofReal (1+a*x) ≤ ENNReal.ofReal (1+2*a*x) := by
  let K := 1+2*b*c/a
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hK' := zero_lt_one.trans_le hK
  refine ⟨K,hK,?_⟩
  intro s x hs hx hu
  have hm : b*x*(c*s/(K*s)) ≤ a*x/2 := by
    have he : 2*b*c ≤ K*a := by unfold K;field_simp;linarith
    field_simp
    linarith [mul_le_mul_of_nonneg_right he hx]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ 1+a*x by positivity),
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ a*x)]

lemma absorb_local {x y u : ℝ≥0∞} (hu : u ≠ ∞)
    (hh : (1+u) * ENNReal.ofReal a ≤ ENNReal.ofReal b)
    (he : ENNReal.ofReal b * x ≤ (1+u) * y) :
    ENNReal.ofReal a * x ≤ y := by
  apply (ENNReal.mul_le_mul_iff_right (by simp : (1:ℝ≥0∞)+u ≠ 0) (by finiteness)).mp
  rw [← mul_assoc]
  exact (mul_le_mul_left hh x).trans he

end Bulk.Shoal
