module

public import Bulk.LobbyBoxes
public import Bulk.CordDilute

/-! # Satisfying the expansion with the enlarged degree bound -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lobby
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
variable {κ₀ : ℝ}
open Foyer
variable {g₀ : ℕ} {d₀ : ℝ}


open Junction
lemma dilute (hv : IsRepulsive v) (hc : Guard v C R) (hθ : 0 < θ)
    (hζ : 0 < ζ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hh : Adjust c (reach A δ) C θ H q y₀ κ₀) (hκ : 0 < κ₀)
    (ha : 1 ≤ A) (hx : A ≤ X) (hx' : 5*W₀+3*A ≤ 2*X)
    (hW : 1 ≤ W₀) (hs : reach A δ ≤ W₀) (hw : Canal.rate W₀ ≤ portion (reach A δ))
    (hD : 1 ≤ D) (hH : 0 < H) (hζ₀ : 64*ζ + H⁻¹ ≤ gain κ₀/4) (hJ : 0 < J) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (d T : ℝ) (k : ℕ), 0 < d → d ≤ d₀ → 0 < T → (√T)^3 ≤ θ*d →
      δ/2 ≤ ((k+1:ℕ):ℝ)*(1/T)*d → ((k+1:ℕ):ℝ)*(1/T)*d ≤ δ → J*√d ≤ 1 →
      Junction.Funds hv d T A X H D (J*√d) ζ y₀ c k → Lobby.Earn v d T (fraction κ₀ A J) := by
  have hr := hc.radius
  have hD₀ := zero_le_one.trans hD
  have hg : 1 ≤ Arcade.limit D := hD.trans (Arcade.limit_ge hD₀)
  obtain ⟨d₁,h₁,hm⟩ := Junction.rate hc.pos (inflation_pos (reach A δ) C θ H) hζ hθ hh.q_pos hg
  refine ⟨min d₁ (min ((1/ζ)^2) (δ/(2*R^2))),by positivity,?_⟩
  intro d T k hd hd' hT ht hl hu hα' he
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd'
  obtain ⟨hd₃,hd₄⟩ := le_min_iff.mp hd₂
  obtain ⟨b,hb,hb',hb₃⟩ := spacing hζ hd hd₃
  have ha₀ := zero_lt_one.trans_le ha
  have ht' : 0 < ((k+1:ℕ):ℝ)*(1/T) := by positivity
  have hh' := hu.trans hδ'
  have hsm := hm hd hd₁ hT ht ht' hh' hb hb₃
  exact Lobby.boxes hv hT hd hh hκ ha hx (span hd ha₀ hδ ht' hl) hJ hα'
    (show 0 < W₀*√(((k+1:ℕ):ℝ)*(1/T)) from mul_pos (zero_lt_one.trans_le hW) (Real.sqrt_pos.mpr ht')) hb hb' hb₃
    (Junction.room hd ht' hW hh' hx') hH hD₀ hh' hζ₀ (fun _ hL => feasible hv hc hd hT ht hh' hL
      (radius hr hd ht' hW hl hd₄) hW hs hw rfl hb hg hh.q_pos hh.half hsm) he

end Bulk.Lobby
