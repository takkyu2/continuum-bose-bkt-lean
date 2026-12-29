module

public import Bulk.ChannelReady

/-! # Uniformly negligible two-hit short-loop error -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Channel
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

open Porch (tick tick_pos tick_full)
open Surfside (Frame)
variable {p : Scale M}

def Rare (G : Model (Leg j)) (ε u : ℝ) (q n : ℕ) :=
  part G n (fun _ => Breakers.total G q) ≤ ENNReal.ofReal (ε*u*n)*Z G n

lemma collect (hi : 0 < I) (he : 0 < ε) (hu : 0 < u) (n : ℕ)
    (hx : 10*I*ε ≤ A) (hh : U ≤ ENNReal.ofReal (4*ε*n)*V) :
    ENNReal.ofReal (2*u*I)*(ENNReal.ofReal (ε*n)*V+U) ≤ ENNReal.ofReal (A*u*n)*V := by
  refine (mul_le_mul_right (add_le_add le_rfl hh) _).trans ?_
  rw [← add_mul,← mul_assoc,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by
    linarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ u*n by positivity)])) _

theorem errors (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) (M : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ p : Scale M in dilute M, ∀ q : ℕ, q*p.ratio ≤ γ →
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (n : ℕ), p.d*L^3 ≤ 2*n → (n:ℝ) ≤ p.d*L^3 →
      ∀ᶠ j in atTop, Rare (mesh hv hL p.hot j) A p.ratio q n := by
  let ε := A/(10*strength v)
  have he : 0 < ε := by unfold ε;positivity
  have hh : 10*strength v*ε ≤ A := (mul_div_cancel₀ A (by positivity : 10*strength v ≠ 0)).le
  obtain ⟨C,R,g⟩ := Inward.guard hv
  obtain ⟨δ,H,hδ,hH,hr⟩ := ready hv hi g he M
  obtain ⟨γ,hγ,he'⟩ := Breakers.estimate g.pos hδ H he
  refine ⟨γ,hγ,?_⟩
  filter_upwards [hr] with p hp q hq
  filter_upwards [hp,Current.turns_bound p.hot p.pos p.lo q] with L hs ht hL n hn hn'
  filter_upwards [hs hL n hn hn'] with j hj
  obtain ⟨b,fr,h⟩ := hj
  obtain ⟨F,_,hf,hm⟩ := h 0
  have ht' : duration (tick p.T j) j = p.time := tick_full _ _
  have he₀ : turns L (duration (tick p.T j) j) q 0 0 ≤ ENNReal.ofReal (2*p.d) := by
    rw [ht'];exact ht
  have hb : b ≤ 2*b := by linarith [fr.radius]
  have h₀ := he' fr p.pos he₀ (by rw [ht'];exact p.lower)
    (by rw [ht'];exact hq) (F:=F) (fun π Y => by
      obtain ⟨J,hj,hc⟩ := hf π Y
      refine ⟨J,fun i hi w hw h => hb.trans (hj.fst _ hi _ hw h),
        fun i hi w hw h => hb.trans (hj.last _ hi _ hw h),?_,hc⟩
      rw [ht']
      exact fun i hi => Marina.stays_end (hj.short hi)
        (mul_nonneg hH (Real.sqrt_nonneg _)))
  have h₂ : 2*p.d*(duration (tick p.T j) j*strength v) = 2*p.ratio*strength v := by
    rw [ht',Scale.ratio];ring
  dsimp only at h₀
  rw [h₂] at h₀
  exact h₀.trans (collect hi he p.ratio_pos n hh hm)

end Bulk.Channel
