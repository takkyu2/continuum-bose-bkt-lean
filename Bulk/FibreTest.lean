module

public import Bulk.FibreRatio
public import Bulk.FibreCost

/-! # Conditional midpoint exchange at finite temperature and volume -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


variable {M e b : ℝ}

lemma price_error (hη : 0 < η) (he : 0 < e) (hp : (cost η^2)^2 * b ≤ e^2+1) :
    (ENNReal.ofReal (cost η)^2)^2 * ENNReal.ofReal b ≤ ENNReal.ofReal e ^ 2 + 1 := by
  have hc := cost_pos hη
  simpa only [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (sq_nonneg _),
    ENNReal.ofReal_pow hc.le,ENNReal.ofReal_add (sq_nonneg _) zero_le_one,ENNReal.ofReal_one,
    ENNReal.ofReal_pow he.le] using ENNReal.ofReal_le_ofReal hp

lemma normalize {w : Wind} {F : Perm (Fin (n+1)) → ℝ}
    (hf : Estimate F k a) (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (he : 0 < e)
    (hM : 0 < M) (hw : 0 < windProb v L T (n+1) w) (j : ℕ)
    (h : let G := exactHeat hv hL (one_div_pos.mpr hT) (n+1)
         k * moment F (slice L G w) + 3 * ((n+1:ℕ):ℝ≥0∞) * mass L w G ≤
         (ENNReal.ofReal a + j + 3 * ((n+1:ℕ):ℝ≥0∞) * (1+ENNReal.ofReal e * ENNReal.ofReal M)) *
           mass L w G) :
    k * cond v L T w F ≤ a + j + 3 * ((n+1:ℕ):ℝ) * (e*M) := by
  dsimp only at h
  rw [moment_eq hf.nonneg hv hL hT,mass_eq hv hL hT] at h
  have hZ := mul_pos hw (Tag.partition_pos hv hL hT (n+1))
  have h₁ : k * cond v L T w F + 3 * ((n+1:ℕ):ℝ) ≤ a + j + 3*((n+1:ℕ):ℝ)*(1^2*(1+e*M)) := by
    apply real_bound (cond_nn hf.nonneg hv hL hT w) hZ one_pos (by positivity) hf.lower n k j
    rw [cond,← mul_assoc (_ / _) (windProb _ _ _ _ _),div_mul_cancel₀ _ hw.ne',
      ENNReal.ofReal_add zero_le_one (mul_pos he hM).le,ENNReal.ofReal_mul he.le,
      ENNReal.ofReal_one,one_pow,one_mul]
    exact h
  linarith only [h₁]

set_option maxHeartbeats 800000 in
lemma test_bound {w : Wind} {F : Perm (Fin (n+1)) → ℝ}
    (hf : Estimate F k a) (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hD : 0 < D)
    (hη : 0 < η) (h₁ : T ≤ D^2) (h₂ : 1 ≤ D*L) (hn : D^3*L^3/2 ≤ ((n+1:ℕ):ℝ))
    (hn' : ((n+1:ℕ):ℝ) ≤ 2*D^3*L^3) (ht : 0 < t) (he : 2^(q+3)*t = 1/T)
    (hM : 0 < M) (hw : 0 < windProb v L T (n+1) w)
    (hr₀ : windProb v L T n 0 ≤ M * windProb v L T (n+1) 0)
    (hrw : windProb v L T (n+1) 0 ≤ M * windProb v L T (n+1) w)
    (hcost : M * (17 * insertionCost v (D^3) T 2) ≤ b^(2^(q+1))) (hb : 0 < b)
    (hE : 0 < e) (hp : (cost η^2)^2 * b ≤ e^2+1) :
    k * cond v L T w F ≤ a + Fintype.card (Palette L (η*Real.sqrt t/2)) +
        3 * ((n+1:ℕ):ℝ) * (e*M) := by
  let s := η*Real.sqrt t/2
  have ha : 0 < s := by unfold s; positivity
  have hr : 0 < 1+η := by positivity
  have hs : ∀ u, ∀ y ∈ bins L s u, ∀ z ∈ bins L s u, ‖y-z‖ ≤ η*Real.sqrt t := by
    intro u y hy z hz
    exact (bins_small ha u _ hy _ hz).trans_eq (by unfold s; ring)
  have hu (i : Fin (n+1)) :
      mass L 0 (dyadicPow (q+3) (widen hv hL ht (1+η) i)) ≤ ENNReal.ofReal b ^ (2^(q+1)) *
        mass L 0 (dyadicPow (q+3) (exactHeat hv hL ht (n+1))) := by
    rw [marked_at hv hL ht hr hT he,exact_time hv hL ht hT he,← ENNReal.ofReal_pow hb.le]
    exact (loose_ratio hv hL hT hD hη h₁ h₂ hn hn' hM hr₀).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcost) _)
  have h := kernel hf (bins_part ha L) hL (heat_invariant hv hL ht _) (exact_star hv hL ht _)
    (widen_star hv hL ht (1+η)) (heat_periodic hv hL ht _)
    (fun i => (loose_periodic hv hL ht (1+η) n).relabel (swap 0 i)) (exact_envelope hv hL ht hη n hs)
    (exact_dom hv hL ht hη) w q hu (by rw [exact_time hv hL ht hT he,mass_eq hv hL hT];exact ENNReal.ofReal_ne_top)
    (price_error hη hE hp) (M:=ENNReal.ofReal M)
    (by rw [exact_time hv hL ht hT he];exact prob_change hv hL hT hM hrw)
  rw [exact_time hv hL ht hT he] at h
  exact normalize hf hv hL hT hE hM hw _ h

end Bulk.Half.Fibre
