module

public import Bulk.CordThermal

/-! # An explicit thermal scale for the lower bound in all directions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cord
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}
open Walk Basin
variable {z₁ z₂ : Point} {X : ℝ}
open Avenue
variable {θ ζ y₀ J W₀ : ℝ}
open Bulk.Cubic
variable {P Q : ℝ} {o w₀ : Space}
variable [NeZero g] {u₁ u₂ : Vertex g} {e : Edge g}
open Dial Gauge
variable {P₀ : ℝ} {J₀ : Walk.Risk n j} {W₁ : Finset (Vertex g)}
open BoseGas2D.Gas.Phase (loss rate)
variable {γ : ℝ} {i₀ : Fin 3}
open Track
variable {g₀ : ℕ} {d₀ : ℝ}


theorem stiffness_bound {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ C : ℝ, 0 < C → ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ →
    0 < T → (√T)^3 ≤ θ*d → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
    d*L^3/2 ≤ (n:ℝ)+1 → (n:ℝ)+1 ≤ 2*d*L^3 → twistBounds v d L T n (C*T/√d) := by
  obtain ⟨θ,hθ,h⟩ := Cord.thermal hv hi
  refine ⟨θ,hθ,?_⟩
  intro C hc
  obtain ⟨d₀,h₀,h'⟩ := h C hc
  refine ⟨d₀,h₀,?_⟩
  intro d T hd hd' hT ht
  obtain ⟨L₀,hL⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and (h' d T hd hd' hT ht))
  exact ⟨L₀,(hL _ le_rfl).1,fun L n hl => (hL L hl).2 n⟩

end Bulk.Cord
