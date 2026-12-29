module

public import Bulk.AtollDock
public import Bulk.PortBound

/-! # Keeping the full trajectory in range at a fixed density excess -/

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


theorem port (hv : IsRepulsive v) (hi : 0 < strength v)
    (he : 0 < ε) (he' : ε < 1) (hρ : 0 < ρ) :
    ∃ ζ A x c δ : ℝ, 0 < ζ ∧ 4 ≤ A ∧ 0 < x ∧ 0 < c ∧ 0 < δ ∧
    ∀ᶠ P : Scale ρ in dilute ρ, ∀ k : ℕ, (k+1:ℕ)*P.ratio ≤ δ →
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (n m : ℕ) (O : Fin m → Space) (b : ℝ),
      Cape.Band P.d P.T ε L n → 0 < m → 0 < b → b ≤ 1/√P.d → P.d*b^3 ≤ ζ →
      Separated L (2*(A/√P.d)) O → (∀ i, ball (O i) (A/√P.d) ⊆ cell L) →
      ∀ᶠ j : ℕ in atTop, sample hv hL P.T n j
        (Port.loss L (A/√P.d) b (1/√P.d) (x*(m/√P.d)) O k) ≤
        fac (-(c*size m P.d P.T))*Surf.Z v L P.T n := by
  obtain ⟨B,H,hB,hH,hE⟩ := Quay.bound hv hi
  obtain ⟨ζ,A,u,c,δ,hζ,hJ,hA,hu,hc,hδ,hl⟩ := dock hv hi he he' hρ H
  have ha := hH.trans_le hJ
  let x := min (u/2) 1
  let a := min (c/2) (x*strength v/16)
  have hx : 0 < x := by unfold x;positivity
  have ha' : 0 < a := by unfold a;positivity
  obtain ⟨δ',hδ',_,hf⟩ := hE A 1 x hJ one_pos hx (min_le_right _ _)
  refine ⟨ζ,A,x,a,min δ δ',hζ,hA,hx,ha',by positivity,?_⟩
  filter_upwards [hl,cheap ρ hB,six ρ ha'] with P hl' ht hs k hk
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hk
  have hd := P.pos
  filter_upwards [hl' (k+1) (Nat.succ_pos _) h₁,hf P.d P.T hd ht.1 ht.2 P.lo]
    with L hl₀ hfar hL n m O b hn hm hb hb' hb₃ h hO
  have hsmall := Dock.shrinks h (by linarith [show 0 < A/√P.d by positivity] :
    A/√P.d ≤ 2*(A/√P.d))
  have hn₀ : 0 ≤ size m P.d P.T := by have := P.hot;unfold size;positivity
  refine Port.estimate hv hL P.hot le_rfl ?_ (hl₀ hL n m O b hn hm hb hb' hb₃ h hO)
    (hfar hL P.hot n m k O hn.1.1.2.1 hsmall (by rw [period];exact h₂)) (hs m hm) ?_ ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [show x ≤ u/2 from min_le_left _ _]) (by positivity)
  · rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (by linarith [show a ≤ c/2 from min_le_left _ _]) hn₀
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [show a ≤ x*strength v/16 from min_le_right _ _]) hn₀

end Bulk.Atoll
