module

public import Bulk.TurnClaim

/-! # Paying for all missing cells and retaining an extensive longest cycle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route
open scoped ENNReal
open Bulk.Cubic (Vertex)



variable {n N b m k : ℕ} [NeZero N] {p : ℝ} {f : ProfileSum n N}

lemma Claim.cost (hf : b^k ≤ N) (hb : 1 ≤ b) (hp : 0 ≤ p)
    (hs : (b:ℝ)^6 * (2*p) ≤ 1/8) {Z : ℝ≥0∞}
    (hr : ∀ V, ∑ π, f π V ≤ Z * ENNReal.ofReal (p^V.card)) :
    ∑ U ∈ (region b k).powerset, toll b m k p U * ∑ π, f π (U.image (embed N)) ≤
      Z * ENNReal.ofReal (m * vol b k) := by
  refine le_trans ?_ (mul_le_mul_right (toll_small hb hp hs k m) Z)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun U hU => ?_
  have he : (U.image (embed N)).card = U.card :=
    Finset.card_image_of_injOn ((embed_inj hf).mono (Finset.mem_powerset.mp hU))
  rw [mul_left_comm Z]
  refine mul_le_mul_right ?_ _
  simpa only [he] using hr (U.image (embed N))

lemma Claim.long (h : Claim b m k p f) (hf : b^k ≤ N) (hb : 1 ≤ b) (hp : 0 ≤ p)
    (hs : (b:ℝ)^6 * (2*p) ≤ 1/8) {Z : ℝ≥0∞} (hz : ∑ π, f π ∅ = Z)
    (hfin : Z ≠ ∞) (hr : ∀ V, ∑ π, f π V ≤ Z * ENNReal.ofReal (p^V.card)) :
    Z * ENNReal.ofReal (2 * (m:ℝ) * vol b k) ≤ ∑ π, f π ∅ * ENNReal.ofReal (longest π) := by
  unfold Claim at h
  rw [hz,show 3 * (m:ℝ) * vol b k = 2*m*vol b k + m*vol b k by ring,
    ENNReal.ofReal_add (by unfold vol;positivity) (by unfold vol;positivity),mul_add] at h
  have ht := h.trans (add_le_add le_rfl (Claim.cost hf hb hp hs hr))
  rw [add_comm,add_comm _ (Z * ENNReal.ofReal (m * vol b k))] at ht
  exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top)).mp ht

end Bulk.Turn
