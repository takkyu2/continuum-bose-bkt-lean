module

public import Bulk.DuneWells

/-! # Uniform negative exponential moment at every sufficiently large box size -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dune
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Half Lagoon Inlet Rivulet Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {o : Space} {L T s t h a b c d ε R x y z : ℝ}
    {C D A H B δ θ α u d₀ : ℝ} {n j k m i q N : ℕ} {U V K M : ℝ≥0∞}

variable {Λ : ℝ} {f : Space → ℝ}

def Result (v : Space → ℝ≥0∞) (L T d δ u B : ℝ) (N : ℕ) :=
  ∀ (m : ℕ) (O : Fin m → Space) (f : Space → ℝ),
    (∀ j, ball (O j) (B/√d) ⊆ cell L) → (∀ p, wells L (B/√d) O p ≤ f p) →
    (∀ p, f p ≤ 1) →
    fac (δ*(d*(1/T))*(m*(u*(1/√d)))) * Current.laplace v L T (-(δ*(d*(1/T)))) f N ≤
      Surf.Z v L T N

lemma radius_room (w : Size d T Λ s q) : 4*Brook.radius s ≤ (4*width Λ)/√d := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr w.density),mul_assoc]
  exact mul_le_mul_of_nonneg_left w.scales.2.2 (by norm_num)

lemma apply_cost (hv : IsRepulsive v) (hi : 0 < strength v) (ha : 0 < A)
    (hL : 0 < L) (hT : 0 < T) (w : Size d T Λ s q) (e : Length d T θ i)
    (c : Margins v δ H A D C u ε Λ θ)
    (hd : d ≤ 1) (ht : (√T)^3 ≤ θ^2*d)
    (h : Ceilings hv hL hT A H d D) (hr : ∀ z, H < ‖z‖ → v z = 0)
    (hz : Slab (A*(d*(1/T))) (δ*(d*(1/T))) N (Surf.Z v L T)) (hN : 4 ≤ N)
    (hk : 2*(i*q) ≤ N) : Result v L T d δ u (4*width Λ) N := by
  have hc := setup ha hi w e c ht h
  have hs := radius_room w
  have h₀ := w.radius_pos
  have h₁ := (w.large c.span).trans (mul_le_of_le_one_right h₀.le (Real.sqrt_le_one.mpr hd))
  intro m O f hO hf hf'
  have hh (j : Fin m) : Shape v L T s ε (O j) q i :=
    ⟨hv,hL,hT,w.legs,e.long,w.time,(ball_subset_ball (by linarith : Brook.radius s ≤
      (4*width Λ)/√d)).trans (hO j),fun z h => hr z (h₁.trans_lt h),c.span.loss,w.wide c.span⟩
  have h₃ := negative hv hL hT hc hz hN hk (wells_meas _ _ O) (wells_per _ _ O)
    (wells_nn _ _ O) (fun p => (hf p).trans (hf' p)) O hh (wells_floor hs L O)
  refine le_trans (mul_le_mul' (fac_le.mpr ?_) (dominate hz.positive v L T _ N O hf)) h₃
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left w.mass_low c.goal.le) (Nat.cast_nonneg m)) hz.positive.le

end Bulk.Dune
