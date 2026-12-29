module

public import Bulk.SieveLaw

/-! # Extensive size in a winding event up to a fixed additive loss -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sieve

open Block Route Wire Classical

variable {b j k : ℕ} {S T U : Finset Point} {p : ℝ}
open scoped ENNReal
open Bulk.Cubic (Vertex)
open Bulk.Turn

variable {N m n : ℕ} [NeZero N] {Z : ℝ≥0∞} {g : Finset (Vertex N) → ℝ≥0∞}

lemma pay_toll (hb : 24 ≤ b) (hp : Fine b p) (hf : b^j ≤ N) (hZ : Z ≠ ∞)
    (hg : Atoms g) (hr : ∀ V, g V ≤ Z * ENNReal.ofReal (p^V.card)) (m : ℕ) :
    ∑ U ∈ sets b j, toll b m j p U * g (U.image (embed N)) ≤
      g ∅ * ENNReal.ofReal (2*m*vol b j) + Z * ENNReal.ofReal (4*(m:ℝ)) := by
  have h := ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (real_cost hb hp hf hZ hg hr) (by positivity : 0 ≤ 4*(m:ℝ)))
  have hn (V) := ne_top_of_le_ne_top (ENNReal.mul_ne_top hZ ENNReal.ofReal_ne_top) (hr V)
  have hv : 0 ≤ vol b j := by unfold vol; positivity
  rw [show 4*(m:ℝ)*((g ∅).toReal*(vol b j/2)+Z.toReal) =
    (g ∅).toReal*(2*m*vol b j)+Z.toReal*(4*m) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (hn _),
    ENNReal.ofReal_toReal hZ] at h
  refine (le_of_eq ?_).trans h
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun U _ =>
    mul_nonneg (by positivity) (mul_nonneg (price_nn hp.1 _ _ _) ENNReal.toReal_nonneg))]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← mul_assoc,ENNReal.ofReal_mul (mul_nonneg (by positivity) (price_nn hp.1 _ _ _)),
    ENNReal.ofReal_toReal (hn _)]
  rfl

theorem longest_event (hb : 24 ≤ b) (hp : Fine b p) (hf : b^j ≤ N) (hZ : Z ≠ ∞)
    {f : ProfileSum n N} (h : Claim b m j p f) (hg : Atoms (fun V => ∑ π, f π V))
    (hr : ∀ V, ∑ π, f π V ≤ Z * ENNReal.ofReal (p^V.card)) :
    (∑ π, f π ∅) * ENNReal.ofReal (m * vol b j) ≤
      (∑ π, f π ∅ * ENNReal.ofReal (longest π)) + Z * ENNReal.ofReal (4*(m:ℝ)) := by
  have hn := ne_top_of_le_ne_top (ENNReal.mul_ne_top hZ ENNReal.ofReal_ne_top) (hr ∅)
  have ht := h.trans (add_le_add le_rfl (pay_toll hb hp hf hZ hg hr m))
  have hv : 0 ≤ vol b j := by unfold vol; positivity
  rw [show 3*(m:ℝ) * vol b j = 2*m*vol b j + m*vol b j by ring,
    ENNReal.ofReal_add (by positivity) (by positivity),mul_add,add_left_comm
      (∑ π, f π ∅ * ENNReal.ofReal (longest π))] at ht
  exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top hn ENNReal.ofReal_ne_top)).mp ht

end Bulk.Sieve
