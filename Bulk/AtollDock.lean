module

public import Bulk.FirthBound
public import Bulk.DockBound

/-! # Well separated endpoints at a fixed density excess -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Atoll
open MeasureTheory Finset
open scoped ENNReal Nat
open Kernel Limit LoopBounds Half Unfold Classical
open Filter Topology
open Basin (fac fac_mul fac_pos fac_le fac_zero fac_fin fac_shift)
open Bay (Paths)
open Quay (sample)
open Pier (size)
open Cane (Separated)
open Metric (ball)
open Channel (Scale dilute)
open Firth (depth cheap)

variable {v : Space → ℝ≥0∞} {L T d b x R A H c δ θ C ε α η K I B D M u ρ X : ℝ}
    {n m j k q : ℕ} {O : Fin m → Space} {y z o : Space}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T} {P : Scale ρ}


lemma six (ρ : ℝ) (hc : 0 < c) :
    ∀ᶠ P : Scale ρ in dilute ρ, ∀ m : ℕ, 0 < m → 6 ≤ c*size m P.d P.T := by
  filter_upwards [depth ρ (6/c)] with P hp m hm
  rw [mul_comm]
  exact (div_le_iff₀ hc).mp (hp m hm)

lemma period (P : Scale ρ) (k : ℕ) : k*(1/P.T)*P.d = k*P.ratio := by
  unfold Channel.Scale.ratio Channel.Scale.time;ring

theorem dock (hv : IsRepulsive v) (hi : 0 < strength v)
    (he : 0 < ε) (he' : ε < 1) (hρ : 0 < ρ) (J : ℝ) :
    ∃ ζ A x c δ : ℝ, 0 < ζ ∧ J ≤ A ∧ 4 ≤ A ∧ 0 < x ∧ 0 < c ∧ 0 < δ ∧
    ∀ᶠ P : Scale ρ in dilute ρ, ∀ q : ℕ, 1 ≤ q → q*P.ratio ≤ δ →
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (n m : ℕ) (O : Fin m → Space) (b : ℝ),
      Cape.Band P.d P.T ε L n → 0 < m → 0 < b → b ≤ 1/√P.d → P.d*b^3 ≤ ζ →
      Separated L (2*(A/√P.d)) O → (∀ i, ball (O i) (A/√P.d) ⊆ cell L) →
      Tide.trace hv hL P.hot (Dock.lost (n:=n) L (A/√P.d) b (1/√P.d) (x*(m/√P.d)) O q) ≤
        fac (-(c*size m P.d P.T))*Surf.Z v L P.T n := by
  obtain ⟨B₁,H₁,hB₁,_,hP⟩ := Returns.bound hv hi
  obtain ⟨B₂,H₂,hB₂,_,hE⟩ := Pier.bound hv hi
  obtain ⟨ζ,A,u,c,δ,hζ,hJ,hA,hu,hc,hδ,hl⟩ :=
    Firth.bound hv hi he he' hρ (max J (max H₁ H₂))
  obtain ⟨hJ',h₁,h₂⟩ := (max_le_iff.trans (and_congr Iff.rfl max_le_iff)).mp hJ
  have ha : 0 < A := by linarith
  let x := min (u/3) 1
  have hx : 0 < x := by unfold x;positivity
  let a := Dock.speed (strength v) c u x
  have ha' : 0 < a := by unfold a Dock.speed;positivity
  obtain ⟨d₀,ζ',hd₀,hζ',hp⟩ := hP (2*A) (x/(2*(2*A)^3)) (by linarith) (by positivity)
  obtain ⟨δ',hδ',_,hf⟩ := hE A 1 x h₂ one_pos hx (min_le_right _ _)
  refine ⟨min ζ ζ',A,x,a,min δ δ',by positivity,hJ',hA,hx,ha',by positivity,?_⟩
  filter_upwards [hl,cheap ρ hB₁,cheap ρ hB₂,six ρ ha',
    (Channel.small_d ρ).eventually (ge_mem_nhds hd₀)] with P hl' h₁' h₂' hs hd' q hq hq'
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp hq'
  have hd := P.pos
  filter_upwards [hl' q hq h₃,hp P.d P.T hd hd' h₁'.1 h₁'.2 P.lo,
    hf P.d P.T hd h₂'.1 h₂'.2 P.lo] with L hl₀ hpack hfar hL n m O b hn hm hb hb' hb₃ h hO
  have hn' := hn.1.1.2.1
  have hr := div_le_div_of_nonneg_right (by linarith : 1 ≤ A) (Real.sqrt_nonneg P.d)
  have hr' : 0 < A/√P.d := by positivity
  have hsmall := Dock.shrinks h (by linarith : A/√P.d ≤ 2*(A/√P.d))
  have hg := hpack n m O b hn' hm hb (le_min_iff.mp hb₃).2
  dsimp only at hg
  rw [show 2*A/√P.d = 2*(A/√P.d) by ring] at hg
  exact Dock.estimate hv hi hd hL P.hot ha le_rfl (by linarith : 1 ≤ A) (by linarith) hx
    (by linarith [show x ≤ u/3 from min_le_left _ _]) h (hs m hm) (hg h)
    (hl₀ hL n m O b hn hm hb (by linarith) (le_min_iff.mp hb₃).1 hsmall hO)
    (hfar hL P.hot n m q O hn' hsmall hq (by rw [period];exact h₄))

end Bulk.Atoll
