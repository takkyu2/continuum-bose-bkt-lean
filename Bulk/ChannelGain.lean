module

public import Bulk.ChannelReady

/-! # Uniform interaction lower bound for the eligible pairs -/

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

def Yield (G : Model (Leg j)) (c u : ℝ) (k n : ℕ) :=
  ENNReal.ofReal (c*u*n)*Z G n ≤ part G n (Marina.contact G k)

def floor (v : Space → ℝ≥0∞) (C δ A H ε M : ℝ) :=
  Surfside.reward v C δ (Marina.headroom A H) ε * (Packing.K/M) * ε

lemma floor_pos (hi : 0 < strength v) (hC : 0 < C) (hδ : 0 < δ) (A H : ℝ)
    (he : 0 < ε) (hM : 0 < M) : 0 < floor v C δ A H ε M :=
  mul_pos (mul_pos (Surfside.reward_pos hi hC hδ _ he) (div_pos Packing.K_pos hM)) he

lemma cap_le (p : Scale M) (hM : 0 < M) (ht : 0 < t) (hx : t ≤ p.time) :
    (Packing.K/M)*p.d ≤ Cabin.crest t := by
  have hd := p.pos
  have h := p.upper
  have hj : p.d*(√t)^3 ≤ M := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Real.sqrt_le_sqrt hx) 3) hd.le).trans h
  rw [Cabin.crest,div_mul_eq_mul_div,div_le_div_iff₀ hM (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left hj Packing.K_pos.le

lemma cost (p : Scale M) (hi : 0 < strength v) (hC : 0 < C) (hδ : 0 < δ) (A H : ℝ)
    (he : 0 < ε) (hM : 0 < M) (ht : 0 < t) (hx : t ≤ p.time) (n : ℕ) :
    ENNReal.ofReal (floor v C δ A H ε M*p.ratio*n) ≤
      ENNReal.ofReal p.time * (ENNReal.ofReal (Marina.factor v C δ A H ε t) * ENNReal.ofReal (ε*n)) := by
  have hr := Surfside.reward_pos hi hC hδ (Marina.headroom A H) he
  have hg := Cabin.crest_pos ht
  rw [Marina.factor,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul p.time_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold floor Scale.ratio
  have hp := p.time_pos
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cap_le p hM ht hx) hr.le)
      (by positivity : 0 ≤ ε*n)) hp.le)

lemma yield_one (he : 0 < ε) (hH : 0 < H) (hA : 0 ≤ A) (hM : 0 < M)
    (hi : 0 < strength v) (hk : 1 ≤ k) (ha : a+1 = 2*(j+1))
    (hr : R ≤ √p.time) (hn : p.d*L^3 ≤ 2*n) (hl : H*√p.time ≤ L)
    (hs : 1 ≤ Marina.size ε * H^3)
    (hp : Prepared hv C R δ A ε p hL n a) :
    let G := mesh hv hL p.hot a
    Z G n ≠ ∞ → Marina.Supply G ε k n →
    part G n (Fairway.returns G L (H*√p.time) k) ≤
      ENNReal.ofReal (4*(ε*Marina.size ε*H^3)*n)*Z G n →
    Yield G (floor v C δ A H ε M) p.ratio k n := by
  intro G hz hu hret
  obtain ⟨b,fr,hf⟩ := hp
  have ht : duration (tick p.T a) a = p.time := tick_full _ _
  have ht' := duration_pos fr.step j
  have ht₀ : duration (tick p.T a) j ≤ p.time := by
    rw [← ht,Surfside.span ha];linarith
  have hh := Marina.conditional ha fr hi he hA hH (by rw [ht];exact hr) p.pos
    (by rw [ht];exact p.lower) hn (by rw [ht];exact hl) hs hk hz hu
    (by rw [ht];exact hf (Surfside.pivot ha)) (by
      rw [ht]
      have hg := Marina.size_pos he
      rw [show 4*(ε*Marina.size ε*H^3)*(n:ℝ) = 4*(Marina.size ε*H^3)*(ε*n) by ring,
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
        ENNReal.ofReal_ofNat] at hret
      exact hret)
  unfold Yield
  change _ ≤ part (gas hv hL fr.step a) n (Marina.contact (gas hv hL fr.step a) k)
  rw [Marina.original ha hv hL fr.step,ht]
  refine (mul_le_mul_left (cost p hi fr.major.pos fr.positive A H he hM ht' ht₀ n) _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right hh _

end Bulk.Channel
