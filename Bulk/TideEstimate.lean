module

public import Bulk.TideLoss

/-! # Exponential cost of insufficient long-cycle labels in a finite box -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tide
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin Marsh Shoal Fen
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}
    {f : Space → ℝ} {π : Perm (Fin n)} {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

lemma estimate (hv : IsRepulsive v) (hi : 0 < strength v)
    (hd : 0 < d) (hT : 0 < T) (hL : 0 < L)
    (hA : 0 < A) (hB : B ≤ A) (hδ : 0 < δ) (hu : 0 < u) (hε : 0 < ε)
    (he : 2048*A^3*ε ≤ u) (hcrit : critical*(√T)^3 ≤ ε*d)
    (hb : b ≤ 2*(A/√d)) (h : Separated L (A/√d) O)
    (hO : ∀ j, Metric.ball (O j) (A/√d) ⊆ cell L)
    (hy : 2 ≤ rate (strength v) δ*(d/T)*target m u d)
    (hl : Dune.Result v L T d δ (4*u) B n)
    (hp : moment v L T (d*strength v/T/2) (shortage L (A/√d) b O) n ≤
      fac (d*strength v/T/2*(ε*(m*(d*(A/√d)^3)))) * Surf.Z v L T n)
    (hs : ∀ f : Space → ℝ, Measurable f → (∀ x z, f (x+period L z) = f x) →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → ∀ a : ℝ, Shore.num v L T k f n a / Shore.den v L T n ≤
      Real.exp (1*(d*strength v/T)*(Shore.vol L f*(critical*(√T)^3 + ε*d)-a))) :
    trace hv hL hT (miss (n:=n) L (A/√d) b (target m u d) O k) ≤
      fac (-(rate (strength v) δ*(d/T)*target m u d)) * Surf.Z v L T n := by
  have hr : 0 < A/√d := by positivity
  have hx : 0 ≤ target m u d := by unfold target;positivity
  refine le_trans ?_ (mul_le_mul_left (combine hd hT hi hx hy) _)
  refine three hv hL hT h hr hb (by positivity) (by positivity)
    (lower hl hd hB h hA hO) (hp.trans (mul_le_mul_left (fac_le.mpr ?_) _)) ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 1024))
      (threshold hd he m)
  refine (hs _ (Dune.wells_meas _ _ _) (Dune.wells_per _ _ _) (Dune.wells_nn _ _ _)
    (zone_le h hr) _).trans (Real.exp_le_exp.mpr ?_)
  linarith [mul_le_mul_of_nonneg_left (below hL hd hA hε he hcrit O)
    (show 0 ≤ d*strength v/T by positivity)]

end Bulk.Tide
