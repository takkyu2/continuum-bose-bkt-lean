module

public import Bulk.NarrowsCount

/-! # Per-particle-number comparison on every sufficiently fine mesh -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Narrows
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds Half
open Filter Topology Littoral
open Basin (fac fac_mul fac_pos fac_le fac_zero fac_fin fac_shift)
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum orbit measurable_links pairSum_nonneg)
open BoseGas2D.Gas.LoopBounds (blockKernel)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : Space → ℝ≥0∞} {L T β t s h d b x R A H c δ θ C ε α η K I B D M u : ℝ}
    {n m j k r l a p q i N : ℕ} {O : Fin m → Space} {y z o : Space} {U V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hh : 0 < h} {hT : 0 < T}
    {Y : Paths n j} {π : Perm (Fin n)} {g w : Leg j → ℝ} {X : ι → Leg j}


open Inward (duration phase duration_pos Guard)
open Inshore (mesh gas mesh_time)
open Breakers (Z)
open Lagoon (turns)
open Marina (Band)
open Classical
variable {γ ξ χ ζ ω₀ d₀ : ℝ}

open AddOne (step)
open Shore (den)
open Channel (Scale dilute twice fine)
open Strait (left right charge paid)
variable {P W γ₀ σ χ₀ ξ₀ y w₀ : ℝ} {G : Model (Leg j)} {S : ℝ≥0∞} {t₀ : Scale M}

def Budget (L T : ℝ) (G : Model (Leg j)) (q : ℕ) : ℕ → ℝ≥0∞ → Prop
  | 0 => fun _ => False
  | k+1 => Fairway.budget L T (paid G q (k+1))

structure Costs (c K P H A : ℝ) : Prop where
  gain : 0 < c
  width : 0 < K
  profit : 0 < P
  clip : 0 < H
  rare : 0 < A

structure Valid (c K P H A u y x : ℝ) (k : ℕ) : Prop where
  order : k*u ≤ K
  more : 2*demand P ≤ c*(k*u)
  tail : 16*Real.exp (y*k) ≤ H*demand P
  error : H*K*A ≤ P*Real.exp (-(x*k))

structure Part (L T : ℝ) (G : Model (Leg j)) (k q n : ℕ) (P x H : ℝ) (V : ℝ≥0∞) : Prop where
  lower : 3*ENNReal.ofReal factor*V ≤ part G n (charge (left G q k H) _)
  upper : ∀ S, Budget L T G q k S → S ≤ target P x k →
    part G n (charge (right G q k H) _) ≤ ENNReal.ofReal factor*V

lemma single (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hc : Costs c K P H A) (hu : 0 < u) (hk : 1 ≤ k) (hq : q ≤ k)
    (hx : Valid c K P H A u y x k)
    (hN : 0 < N) (hn : N+k ≤ n) (hn' : n ≤ 2*N)
    (hr : Fairway.Ratios v L T y n)
    (hf : fac (-(x*k)-4)*Surf.Z v L T N ≤ Surf.Z v L T n)
    (hd : Surf.Z v L T n ≤ Surf.Z v L T N) (hd' : Surf.Z v L T (n-k) ≤ Surf.Z v L T N)
    (h₁ : ∀ᶠ j in atTop, Channel.Yield (mesh hv hL hT (twice j)) c u k n)
    (h₂ : ∀ᶠ j in atTop, Channel.Rare (mesh hv hL hT (twice j)) A u q n) :
    ∀ᶠ j in atTop, Part L T (mesh hv hL hT (twice j)) k q n P x H
      (base P x k N (Surf.Z v L T N)) := by
  have hnk : k < n := by omega
  have hbp := base_pos hv hL hT hc.profit hN x k
  have hb := bare_upper hv hL hT hk hnk hr
  rcases k with _|k
  · omega
  filter_upwards [h₁,h₂,fine.eventually (z_close hv hL hT n),
    fine.eventually (Marina.finite hv hL hT n),fine.eventually hb,
    fine.eventually (Fairway.bound hv hL hT hnk hbp)] with j hj hj' hz hz' h₀ hp
  refine ⟨(wide_lower hc.profit (by omega) hf hz.1).trans
    (harvest (demand_pos hc.profit) hc.clip hq hx.more hx.tail hj hz' h₀),?_⟩
  intro S hb' hs
  exact high_cost (wide_error hc.rare hc.clip hu hx.order hn' hx.error hj'
      (hz.2.trans (mul_le_mul_right hd _))) (wide_paid hs hn' hd'
    (hp _ _ (Strait.paid_meas ..) (Strait.paid_le _ _ _) hb'))

end Bulk.Narrows
