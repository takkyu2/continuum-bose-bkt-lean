module

public import Bulk.CoveCount

/-! # An excess of particles forces at least one high increment -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

variable {Z : ℕ → ℝ} {U : ℕ → ℝ} {d δ : ℝ}

lemma tension (hz : ∀ i, 0 < Z i) (hu : ∀ i, 0 ≤ U i)
    (he : 0 < ε) (he' : ε < 1) (hd : 0 < d) (hD : d ≤ D) (h₀ : 0 ≤ x) (h₁ : x ≤ D)
    (hs : ∑ i ∈ range k, U i ≤ (1-ε)*d + ε*d/4) (hw : 0 ≤ w) (hw' : w ≤ ε/4)
    (h : Z (n+k+1)*D ≤ (∑ i ∈ range k, U i * Z (n+k-i)) + w * (Z (n+1) * x))
    (hr : ∀ i, n+1 ≤ i → i ≤ n+k+1 → Z i ≤ (1+ε/4)*Z (n+k+1)) : False := by
  let W := (1+ε/4)*Z (n+k+1)
  have hW : 0 < W := mul_pos (by positivity) (hz _)
  have ha : (∑ i ∈ range k, U i * Z (n+k-i)) ≤ ((1-ε)*d + ε*d/4)*W := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs hW.le)
    rw [sum_mul]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hr _ ?_ ?_) (hu i)
    · have := mem_range.mp hi; omega
    omega
  have hb : w * (Z (n+1)*x) ≤ ε/4*(W*D) :=
    mul_le_mul hw' (mul_le_mul (hr _ le_rfl (by omega)) h₁ h₀ hW.le)
      (mul_nonneg (hz _).le h₀) (by positivity)
  have h₃ : ((1-ε)*d + ε*d/4)*W + ε/4*(W*D) ≤ (1-ε/2)*W*D := by
    have hh : (1-ε)*d + ε*d/4 ≤ (1-3*ε/4)*D := by
      nlinarith [mul_le_mul_of_nonneg_left hD (show 0 ≤ 1-3*ε/4 by linarith)]
    linarith only [mul_le_mul_of_nonneg_right hh hW.le]
  have hg : (1-ε/2)*(1+ε/4) < 1 := by nlinarith
  have hp := (h.trans (add_le_add ha hb)).trans h₃
  unfold W at hp
  rw [← mul_assoc] at hp
  exact (mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left (hz _) hg) (hd.trans_le hD)).not_ge hp

end Bulk.Cove
