module

public import Bulk.NarrowsPart

/-! # Comparing the full interval on one time mesh -/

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

lemma combined (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hd : 0 < d) (hP : 0 < P) (hR : Strait.Reverse (2*strength v*K) p)
    (hk : k*(d*(1/T)) ≤ K)
    (h₀ : turns L (1/T) q 0 0 ≤ ENNReal.ofReal (2*d)) (hq : 1 ≤ q) (hk' : q ≤ k)
    (hp : (p:ℝ)*(2*strength v)*(q*(d*(1/T))) ≤ 1) (hN : 0 < N)
    (h : ∀ n, N+k ≤ n → n ≤ N+k+p*q+p*q →
      ∀ᶠ j in atTop, Part L T (mesh hv hL hT (twice j)) k q n P x H
        (base P x k N (Surf.Z v L T N))) :
    ∀ᶠ j in atTop, ∀ S, Budget L T (mesh hv hL hT (twice j)) q k S → target P x k ≤ S := by
  filter_upwards [finite h] with j hj S hs
  have hh := Strait.physical hv hL hT hd hR hk le_rfl h₀ hq hk' hp
    (le_refl (N+k+p*q+p*q)) (N+k) (twice j) H
  exact thesis hh (base_pos hv hL hT hP hN x k) (base_fin ENNReal.ofReal_ne_top _ _ _ _)
    (fun n ha hb => (hj n ha (by omega)).lower)
    (fun ht n ha hb => (hj n ha hb).upper S hs ht)

def High (v : Space → ℝ≥0∞) (p : Scale M) (hv : IsRepulsive v) (ε P : ℝ) (k q : ℕ) :=
  ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (a : ℕ), Interior p.d p.T ε L (a+1) →
    ∀ᶠ j in atTop, ∀ S, Budget L p.T (mesh hv hL p.hot (twice j)) q k S →
      target P (slope v L p.T a) k ≤ S

end Bulk.Narrows
