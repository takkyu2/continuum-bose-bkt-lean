module

public import Bulk.NarrowsCombine

/-! # A lower bound for every admissible budget at an interior particle number -/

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

lemma high (hv : IsRepulsive v) (hi : 0 < strength v) (he : 0 < ε)
    (hc : Costs c K P H A)
    (hR : Strait.Reverse (2*strength v*K) p)
    (hq : 1 ≤ q) (hk : q ≤ k)
    (hp : (p:ℝ)*(2*strength v)*(q*t₀.ratio) ≤ 1)
    (hV : ∀ x ≤ t₀.peak (strength v), Valid c K P H A t₀.ratio (t₀.peak (strength v)) x k)
    (hg : ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (n : ℕ), Band t₀.d t₀.T ε L n →
      ∀ᶠ j in atTop, Channel.Yield (mesh hv hL t₀.hot (twice j)) c t₀.ratio k n)
    (hl : ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (n : ℕ), t₀.d*L^3 ≤ 2*n →
      (n:ℝ) ≤ t₀.d*L^3 → ∀ᶠ j in atTop,
      Channel.Rare (mesh hv hL t₀.hot j) A t₀.ratio q n)
    (hs : ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, Band t₀.d t₀.T ε L (n+1) →
      1 ≤ step (den v L t₀.T) n) :
    High v t₀ hv ε P k q := by
  have h₁ := t₀.pos
  have ht : t₀.peak (strength v)*((p*q+p*q:ℕ):ℝ) ≤ 3 := by
    rw [Scale.peak_eq,Nat.cast_add,Nat.cast_mul]
    linarith only [hp]
  have h₂ := hq.trans hk
  have h₃ := forward hv t₀.pos t₀.hot h₂ ht
  filter_upwards [hg,hl,hs,h₃,interior t₀.pos he t₀.T (k+(p*q+p*q)),
    Shore.activity hv hi t₀.pos t₀.hot,Current.turns_bound t₀.hot t₀.pos t₀.lo q]
    with L hg' hl' hs' hf hi' hr ht' hL a ha
  obtain ⟨_,hb⟩ := hi' _ ha
  have hy : step (den v L t₀.T) a ≤ Real.exp (t₀.peak (strength v)) := hr a ha.1.2.1
  have hv' := hV _ (log_le hv hL t₀.hot hy)
  have hz := hf a (hb _ (by omega) le_rfl).1.2.1 (hs' a ha.1) hy
  refine combined hv hL t₀.hot h₁ hc.profit hR hv'.order ht' hq hk hp
    (Nat.succ_pos a) (H:=H) (fun n hn hn' => ?_)
  have hd (m : ℕ) (hm : a+1 ≤ m) (hm' : m ≤ n) : Surf.Z v L t₀.T m ≤ Surf.Z v L t₀.T (a+1) :=
    descending hv hL t₀.hot hm fun i hi hi' => hs' i (hb (i+1) (by omega) (by omega)).1
  obtain ⟨hb',hu⟩ := hb n (by omega) (by omega)
  exact single hv hL t₀.hot hc t₀.ratio_pos h₂ hk hv' (Nat.succ_pos a) hn hu
    (fun i hi => hr i ((Nat.cast_le.mpr hi).trans hb'.2.1))
    (hz n (by omega) (by omega)) (hd n (by omega) le_rfl) (hd _ (by omega) (by omega))
    (hg' hL n hb') (fine.eventually (hl' hL n hb'.1 hb'.2.1))

end Bulk.Narrows
