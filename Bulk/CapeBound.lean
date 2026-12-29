module

public import Bulk.CapeSelect

/-! # Uniform negative exponential moment of the occupation by long cycles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cape
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds
open Half hiding fraction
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


open Unfold
open BoseGas2D.Gas.LoopBounds (blocks blockKernel blockNext)
open Inshore (gas mesh)
open Fairway (kernel width)
open Strait (paid)
open Deck (flag)
open Classical
variable {G : Model (Leg j)} {P Q : Leg j} {X' : ι → Leg j} {Y' : Paths n j}
    {x' y' z' : Space} {f g' : Space → ℝ≥0∞}

open Anchor (apply₂)
open Canal (bridge)
variable {W W' : Paths (k+1) j → Space → ℝ≥0∞} {K₀ : Space → Space → ℝ≥0∞}

open Shoal (Inside)
open Lagoon (disk)
open Inward (duration)
open Metric (ball)
variable {ρ B₀ : ℝ}

open ChannelLoop (Source)
open Fjord (door gate size)
open Inward (duration_pos Guard potential potential_meas phase)
open Canal (chain)
open BoseGas2D.Gas.LoopBounds (lintegral_blocks lintegral_pi_succ lintegral_pi_zero)
variable {hm : Measurable (Function.uncurry W)} {F : Leg a → ℝ≥0∞}

open Sound (fraction localSource cross base)
open Shore (dens)
open BoseGas2D.Gas (pairSum_comp)
open BoseGas2D.Gas.LoopBounds (links_blocks)
variable {Z : Paths (l+1) j} {Y₀ : Paths p j} {γ e a₀ : ℝ}

open Strait (Lawful Root view charge)
open Shore (dens_meas)
variable {f₀ g₀ : Leg j → ℝ} {F₀ U₀ : Obs (Leg j)} {τ σ₀ : ℝ}
    {π₀ : Perm ι} {W₀ : Finset ι}

variable {u₀ : ℕ → ℝ} {f₁ : Fin m → Leg j → ℝ} {a₁ b₁ : ℝ}

open Swale (tilt suffix plain tally)
open Narrows (Interior slope)
open Channel (Scale dilute twice)
variable {P : Scale ρ} {X₀ Y₁ : ℕ → ℝ≥0∞} {h₀ γ₀ : ℝ}

open Cane (Separated)
open Sound (indicator)
open Spread (vol)
variable {Q₀ : Fin m → Space}

def Accepted (hv : IsRepulsive v) (P : Scale ρ) (ε A B α : ℝ) (q : ℕ) :=
  ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (n m : ℕ) (O : Fin m → Space),
    Band P.d P.T ε L n → 0 < m → Separated L (A/√P.d) O →
    (∀ i, ball (O i) (A/√P.d) ⊆ cell L) →
    ∀ᶠ j : ℕ in atTop, Quay.sample hv hL P.T n (twice j)
      (tiltAt q (α*P.ratio) (visits L (A/√P.d) O)) ≤
      fac (-(α/(16*B)*Pier.size m P.d P.T))*Surf.Z v L P.T n

lemma accept (hv : IsRepulsive v) (hi : 0 < strength v) (P : Scale ρ)
    (hA : 0 < A) (hB : 1 ≤ B) (he : 0 < ε) (ha : 1 ≤ A^3*vol 1*ε)
    (hα : 0 < α) (hi' : α ≤ strength v) (hu : α*P.ratio ≤ 1)
    (h₀ : 8*(B*√P.d) ≤ α*P.ratio)
    (h₁ : 8 ≤ α*P.ratio * Real.exp (Swale.cutoff (α*P.ratio) (B*√P.d) 1/2))
    (hf : Tern.Offer hv P ε A B α q) :
    Accepted hv P ε A B α q := by
  obtain ⟨l,hl,hf⟩ := hf
  have hd := P.pos
  have hB' := one_pos.trans_le hB
  have hx := P.ratio_pos
  have ht := ((tendsto_pow_atTop (α:=ℝ) (by decide : (3:ℕ) ≠ 0)).const_mul_atTop
    (mul_pos he hd)).eventually (eventually_ge_atTop ((l:ℝ)+2))
  filter_upwards [hf,ht,Shore.activity hv hi hd P.hot,Current.turns_bound P.hot hd P.lo q]
    with L h hf₀ hs hc hL n m O hn hm hO ho
  obtain ⟨hn',hb⟩ := needed hL hd hA hB he ha hO ho hn hf₀
  obtain ⟨i,hb',hs',hy,hpk⟩ := select hv hL P hα hi' hu hn' hb
    (fun k hk => Narrows.log_le hv hL P.hot (hs k hk))
  obtain ⟨hs₀,hs₁⟩ := small P hα hB' h₀ h₁ hm
  filter_upwards [h hL i hb' hs',mesh_bound hv hL P.hot (cap n m (B*√P.d)+(l+1))]
    with j hj hu'
  rw [← Inshore.sample hv hL P.hot (fun _ => tiltAt_meas (visits_meas ..) _ _ _),
    show α/(16*B)*Pier.size m P.d P.T = Swale.cutoff (α*P.ratio) (B*√P.d) m/2 by
      unfold Swale.cutoff Pier.size Channel.Scale.ratio Channel.Scale.time;ring]
  refine finite (f₁:=fun i => fraction L (A/√P.d) (O i)) (fun r => ?_)
    (by positivity) (by positivity) hm hs₀ hl (fun i => fraction_meas ..)
    (fun i z => Sound.fraction_nn ..) (visits_le hO (by positivity))
    (by unfold cap;omega) (charge hv hL P hc) (by positivity) hy
    (reserve _ _ _ _ (by positivity)) hs₁ hpk hu'
  rw [show slope v L P.T i - α*P.ratio - α*P.ratio =
    slope v L P.T i - 2*(α*P.ratio) by ring]
  exact hj _ (ho r)


theorem bound (hv : IsRepulsive v) (hi : 0 < strength v)
    (he : 0 < ε) (he' : ε < 1) (hρ : 0 < ρ) (J : ℝ) :
    ∃ A B α δ : ℝ, J ≤ A ∧ 1 ≤ A ∧ 1 ≤ B ∧ 0 < α ∧ α ≤ strength v ∧ 0 < δ ∧
      ∀ᶠ P : Scale ρ in dilute ρ, ∀ q : ℕ, 1 ≤ q → q*P.ratio ≤ δ →
        Accepted hv P ε A B α q := by
  have hv₁ := Spread.vol_pos zero_lt_one
  obtain ⟨A,B,α,δ,hJ,hA,hB,hα,hα',hδ,h⟩ :=
    Tern.offer hv hi he he' hρ (max J (1/(vol 1*ε)))
  have ha : 1 ≤ A^3*vol 1*ε := by
    rw [mul_assoc,← div_le_iff₀ (by positivity)]
    exact ((le_max_right _ _).trans hJ).trans (le_self_pow₀ hA (by decide))
  refine ⟨A,B,α,δ,(le_max_left _ _).trans hJ,hA,hB,hα,hα',hδ,?_⟩
  have hu : Tendsto (fun P : Scale ρ => α*P.ratio) (dilute ρ) (𝓝 0) := by
    simpa using (Channel.small_u ρ).const_mul α
  filter_upwards [h,bounds ρ hα (one_pos.trans_le hB),hu.eventually (ge_mem_nhds zero_lt_one)]
    with P hp hb hu' q hq hq'
  exact accept hv hi P (one_pos.trans_le hA) hB he ha hα hα' hu' hb.1 hb.2 (hp q hq hq')

end Bulk.Cape
