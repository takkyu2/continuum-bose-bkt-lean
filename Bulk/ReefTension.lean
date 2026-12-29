module

public import Bulk.ReefMass

/-! # A lower bound on one of the nearby successive ratios -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S U : Finset (Fin n)} {i l : Fin n}

variable {Z R : ℕ → ℝ} {x D : ℝ}

lemma pressure (hz : ∀ i, 0 < Z i) (hu : ∀ i, 0 ≤ R i)
    (hb : 0 < b) (hb' : b ≤ 1/2) (hd : 0 < d) (hD : d ≤ D) (h₀ : 0 ≤ x) (h₁ : x ≤ D)
    (hs : ∑ i ∈ range k, R i ≤ b*d/8)
    (h : (1+b)*(Z (n+k+1)*D) ≤ 2*(∑ i ∈ range k, R i * Z (n+k-i)) + Z (n+1)*x)
    (hr : ∀ i, n+1 ≤ i → i ≤ n+k+1 → Z i ≤ (1+b/4)*Z (n+k+1)) : False := by
  let W := (1+b/4)*Z (n+k+1)
  have hW : 0 < W := mul_pos (by positivity) (hz _)
  have ha : (∑ i ∈ range k, R i * Z (n+k-i)) ≤ b*D/8 * W := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs.trans (by gcongr)) hW.le)
    rw [sum_mul]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hr _ ?_ ?_) (hu i)
    · have := mem_range.mp hi; omega
    omega
  have hx : Z (n+1)*x ≤ W*D := mul_le_mul (hr _ le_rfl (by omega)) h₁ h₀ hW.le
  have hj : (1+b)*(Z (n+k+1)*D) ≤ (1+b/4)*(W*D) := by linarith only [h,ha,hx]
  have hg : (1+b/4)*(1+b/4) < 1+b := by nlinarith
  unfold W at hj
  rw [mul_assoc (1+b/4),← mul_assoc (1+b/4) (1+b/4)] at hj
  exact (mul_lt_mul_of_pos_right hg (mul_pos (hz _) (hd.trans_le hD))).not_ge hj

end Bulk.Reef
