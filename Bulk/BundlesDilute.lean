module

public import Bulk.BundlesFeasible
public import Bulk.BundlesBoxes
public import Bulk.CordDilute

/-! # Eventual stiffness for any admissible number of bundles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bundles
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


open Track
variable {γ ξ τ₀ κ μ J₀' : ℝ} {g₀ : ℕ} {d₀ : ℝ}
open Junction

lemma dilute (hv : IsRepulsive v) (hc : Guard v C R) (hζ : 0 < ζ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hh : Tune c (reach A δ) C θ H q y₀)
    (h : Budget (reach A δ) C θ H q y₀ D ζ ε ξ μ κ c)
    (ha : 1 ≤ A) (hx : A ≤ X) (hx' : 5*W₀+3*A ≤ 2*X)
    (hW : 1 ≤ W₀) (hs : reach A δ ≤ W₀) (hw : Canal.rate W₀ ≤ portion (reach A δ))
    (hD : 0 < D) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (d T α : ℝ) (k f : ℕ), 0 < d → d ≤ d₀ → d ≤ T → (√T)^3 ≤ θ*d →
      δ/2 ≤ ((k+1:ℕ):ℝ)*(1/T)*d → ((k+1:ℕ):ℝ)*(1/T)*d ≤ δ →
      1 ≤ f → (f:ℝ)*T ≤ κ*√d → 0 < α → α ≤ 1 →
      Junction.Funds hv d T A X H (D*f) α ζ (2*y₀) (4*(c*f)) k →
      Cord.Earn v d T (Cord.amplitude (A/√d) d T f) := by
  have hr := hc.radius
  refine ⟨min ((1/ζ)^2) (δ/(2*R^2)),by positivity,?_⟩
  intro d T α k f hd hd' hT ht hl hu hf hf' hα hα' he
  obtain ⟨hd₃,hd₄⟩ := le_min_iff.mp hd'
  obtain ⟨b,hb,hb',hb₃⟩ := spacing hζ hd hd₃
  have ha₀ := zero_lt_one.trans_le ha
  have hT' := hd.trans_le hT
  have ht' : 0 < ((k+1:ℕ):ℝ)*(1/T) := by positivity
  have hh' := hu.trans hδ'
  exact Bundles.boxes hv hT' hd hh hf ha hx (span hd ha₀ hδ ht' hl) hα hα' hb hb' hb₃
    (Junction.room hd ht' hW hh' hx') (by positivity) (h.reject f)
    (fun _ hbl hL => Bundles.feasible hv hc hd hT ht hf' hh' hL (radius hr hd ht' hW hl hd₄)
      hW hs hw rfl hb hbl hb₃ hD hh h) he

end Bulk.Bundles
