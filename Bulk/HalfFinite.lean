module

public import Bulk.HalfRatio
public import Bulk.HalfBins

/-! # A finite-volume bound for a pair sampled without replacement -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv
open scoped ENNReal
namespace Bulk.Half
open RareArms Chessboard

variable {v : Space → ℝ≥0∞} {D L T t u η : ℝ} {n q : ℕ}

lemma heat_at (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hu : 0 < u)
    (he : 2^q*t = u) (n : ℕ) :
    dyadicPow q (heat hv hL ht n) = heat hv hL hu n := by
  subst u
  exact heat_pow hv hL ht n q

lemma wide_at (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hu : 0 < u)
    (he : 2^q*t = u) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    dyadicPow q (wide hv hL ht r n) = wide hv hL hu r n := by
  subst u
  exact wide_pow hv hL ht hr n q

variable {F : Perm (Fin (n+1)) → ℝ} {k : ℕ} {a₀ : ℝ}

lemma test_nn (hf : Estimate F k a₀) (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) :
    0 ≤ boseMean v L T (n+1) (fun π _ => F π) := by
  rw [Tag.mean_eq]
  exact div_nonneg (Tag.mass_nonneg (Limit.isDominated_planeKernel hv.measurable L
    (one_div_pos.mpr hT)) hf.nonneg) (Tag.partition_pos hv hL hT _).le

lemma real_bound {x z c b : ℝ} (hx : 0 ≤ x) (hz : 0 < z) (hc : 0 < c) (hb : 0 < b)
    (ha : 0 ≤ a₀) (n k j : ℕ) (he :
    k * ENNReal.ofReal (x*z) + 3 * ((n+1:ℕ):ℝ≥0∞) * ENNReal.ofReal z ≤
    (ENNReal.ofReal a₀ + j + 3*((n+1:ℕ):ℝ≥0∞)*(ENNReal.ofReal c ^ 2 * ENNReal.ofReal b)) *
      ENNReal.ofReal z) :
    k * x + 3 * ((n+1:ℕ):ℝ) ≤ a₀ + j + 3 * ((n+1:ℕ):ℝ) * (c^2*b) := by
  apply le_of_mul_le_mul_right _ hz
  rw [add_mul,mul_assoc (k:ℝ)]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  simp (disch := positivity) only [ENNReal.ofReal_add,
    ENNReal.ofReal_mul, ENNReal.ofReal_pow,
    ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]
  rwa [ENNReal.ofReal_mul hx] at he

set_option maxHeartbeats 700000 in
lemma test_bound (hf : Estimate F k a₀) (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hD : 0 < D)
    (hη : 0 < η) (h₁ : T ≤ D^2) (h₂ : 1 ≤ D*L) (hn : D^3*L^3/2 ≤ ((n+1:ℕ):ℝ))
    (hn' : ((n+1:ℕ):ℝ) ≤ 2*D^3*L^3)
    (ht : 0 < t) (he : 2^(q+2)*t = 1/T)
    (hcost : 17 * insertionCost v (D^3) T 2 ≤ Real.exp (2*η)^(2^(q+1))) :
    k * boseMean v L T (n+1) (fun π _ => F π) + 3 * ((n+1:ℕ):ℝ) ≤
      a₀ + Fintype.card (Palette L (η*Real.sqrt t/2)) +
        3 * ((n+1:ℕ):ℝ) * (cost η ^ 2 * Real.exp (2*η)) := by
  let a := η*Real.sqrt t/2
  have ha : 0 < a := by unfold a; positivity
  have hb := one_div_pos.mpr hT
  have hr : 0 < 1+η := by positivity
  have hd : ∀ u, ∀ y ∈ bins L a u, ∀ z ∈ bins L a u, ‖y-z‖ ≤ η*Real.sqrt t := by
    intro u y hy z hz
    exact (bins_small ha u _ hy _ hz).trans_eq (by unfold a; ring)
  have hw (i : Fin (n+1)) :
      tr (dyadicPow (q+2) (markedHeat hv hL ht (1+η) i)) ≤
        ENNReal.ofReal (Real.exp (2*η)) ^ (2^(q+1)) *
          tr (dyadicPow (q+2) (heat hv hL ht (n+1))) := by
    rw [markedHeat,relabel_pow,tr_relabel,wide_at hv hL ht hb he hr,heat_at hv hL ht hb he,
      ← ENNReal.ofReal_pow (Real.exp_pos _).le]
    exact (wide_ratio hv hL hT hD hη h₁ h₂ hn hn').trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcost) _)
  have h := kernel_bound hf (bins_part ha L) (heat_perm hv hL ht _) (heat_star hv hL ht _)
    (marked_star hv hL ht (1+η)) (heat_envelope hv hL ht hη n hd) q hw
  rw [heat_at hv hL ht hb he,heat_moment hf hv hL hT,heat_tr hv hL hT] at h
  exact real_bound (test_nn hf hv hL hT) (Tag.partition_pos hv hL hT _) (cost_pos hη)
    (Real.exp_pos _) hf.lower n k _ h

lemma finite_bound (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hD : 0 < D)
    (hη : 0 < η) (h₁ : T ≤ D^2) (h₂ : 1 ≤ D*L) (hn : D^3*L^3/2 ≤ ((n+1:ℕ):ℝ))
    (hn' : ((n+1:ℕ):ℝ) ≤ 2*D^3*L^3)
    (ht : 0 < t) (he : 2^(q+2)*t = 1/T)
    (hcost : 17 * insertionCost v (D^3) T 2 ≤ Real.exp (2*η)^(2^(q+1))) :
    2 * n * pairProbability v L T n + 3 * ((n+1:ℕ):ℝ) ≤
      ((n+1:ℕ):ℝ) + Fintype.card (Palette L (η*Real.sqrt t/2)) +
        3 * ((n+1:ℕ):ℝ) * (cost η ^ 2 * Real.exp (2*η)) := by
  simpa only [Nat.cast_mul,Nat.cast_ofNat,pairProbability,fraction] using
    test_bound (pair_estimate n) hv hL hT hD hη h₁ h₂ hn hn' ht he hcost

end Bulk.Half
