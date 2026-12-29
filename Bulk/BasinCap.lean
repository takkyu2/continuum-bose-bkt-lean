module

public import Bulk.BasinWinner
public import Bulk.BasinBoost

/-! # Returning to the original tilt after using the upper density bound -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Basin
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet Current
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {f : Space → ℝ} {o p : Space} {L T s t h a b c d ε R x y z : ℝ}
    {n j k m i q N : ℕ} {U V K M : ℝ≥0∞} {Z Y : ℕ → ℝ≥0∞}

def Cap (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (x s : ℝ) (M : ℝ≥0∞) :=
  ∀ (W : Space → ℝ≥0∞), Measurable W → (∀ p, 1 ≤ W p) → (∀ p, W p ≤ fac x) →
    ∀ (n : ℕ) (V : ℝ≥0∞), (∀ j ≤ n+1, total v L t W j ≤ V) →
      ∀ o, loadAt hv hL ht W s n o ≤ M*V

variable {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t}

lemma boosted (w : Winner x a N n Y)
    (hu : ∀ p, W p ≤ 1) (hl : ∀ p, 1 ≤ fac a * W p) :
    (∀ p, 1 ≤ boost x W p) ∧ ∀ p, boost x W p ≤ fac x := by
  have hx : a ≤ x := by linarith [w.pos,w.slope]
  exact ⟨fun p => (hl p).trans (mul_le_mul_left (fac_le.mpr hx) _),
    fun p => mul_le_of_le_one_right' (hu p)⟩

lemma more (w : Winner x a N (n+1) (total v L t W)) (hW : Measurable W)
    (hu : ∀ p, W p ≤ 1) (hl : ∀ p, 1 ≤ fac a * W p) (hk : n+1+k ≤ 2*N)
    (hc : Cap hv hL ht x s M) (o : Space) :
    loadAt hv hL ht W s (n+k) o ≤ M * (fac (-(8*a*k))*total v L t W (n+1)) := by
  obtain ⟨h₁,h₂⟩ := boosted w hu hl
  have hh := hc _ (boost_meas x hW) h₁ h₂ (n+k)
    (fac ((n+1+k:ℕ)*x-8*a*k)*total v L t W (n+1))
    (fun j hj => by rw [total_boost]; exact w.tilted (by omega) hk) o
  rw [load_boost hv hL ht hW] at hh
  apply (ENNReal.mul_le_mul_iff_right (fac_pos ((n+k+1:ℕ)*x)).ne' (fac_fin _)).mp
  refine hh.trans_eq ?_
  rw [mul_left_comm (fac _),← mul_assoc (fac _),fac_mul]
  rw [show (↑(n+k+1:ℕ):ℝ)*x + -(8*a*k) = ((n+1+k:ℕ):ℝ)*x - 8*a*k by push_cast;ring]

end Bulk.Basin
