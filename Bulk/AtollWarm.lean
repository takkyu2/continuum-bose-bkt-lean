module

public import Bulk.AtollBoxes
public import Bulk.BundlesCount

/-! # A uniform lower bound on the nondegenerate thermal band -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Atoll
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
open Porch
open Channel (Scale)
variable {ρ e₀ : ℝ}


open Junction (reach length)


theorem bound (hv : IsRepulsive v) (hi : 0 < strength v)
    (he₀ : 0 < e₀) (he₀' : e₀ < 1) (hρ : 0 < ρ) :
    ∃ A κ : ℝ, 1 ≤ A ∧ 0 < κ ∧
      ∀ᶠ p : Scale ρ in Channel.dilute ρ, ∀ f : ℕ, 1 ≤ f → (f:ℝ)*p.T ≤ κ*√p.d →
        Earn v e₀ p.d p.T (Cord.amplitude (A/√p.d) p.d p.T f) := by
  obtain ⟨C,R,hc⟩ := Inward.guard hv
  obtain ⟨ζ,δ,A,X₀,hζ,hδ,hδ',hA,hX₀,he⟩ := candidates hv hi he₀ he₀' hρ
  have ha : 0 < A := by linarith
  obtain ⟨W₀,hW,hs,hw⟩ := Cabin.enough (reach A δ)
  let X := max X₀ (5*W₀+3*A)
  have hx₀ : X₀ ≤ X := le_max_left ..
  have hx₁ : 5*W₀+3*A ≤ X := le_max_right ..
  have hx : A ≤ X := by linarith
  obtain ⟨H,hH,h⟩ := he X hx₀
  obtain ⟨c,q,y,hh⟩ := Bundles.tune (reach A δ) C (1/critical) H
  obtain ⟨J,D,κ₀,hJ,hD,hκ₀,hmarks⟩ := h c y hh.y_pos
  obtain ⟨ε,ξ,μ,κ,hκ,hcost⟩ := Bundles.budget hh hc.pos hζ hD hκ₀
  obtain ⟨d₂,h₂,he'⟩ := screen (e₀:=e₀) hv hc hζ hδ hδ' hh hcost (by linarith) hx
    (by linarith : 5*W₀+3*A ≤ 2*X) hW hs hw hD
  refine ⟨A,κ,by linarith,hcost.mult,?_⟩
  have ht₂ : 1 ≤ 2/δ := (le_div_iff₀ hδ).mpr (by linarith)
  filter_upwards [hmarks,warmer ρ,Firth.cheap ρ ht₂,
    (Channel.small_d ρ).eventually (ge_mem_nhds h₂)] with p hp hT ht hd' f hf hf'
  have hd := p.pos
  obtain ⟨k,hk,hk'⟩ := length hd hδ ht.2
  obtain ⟨ha',hm⟩ := hp k f hk' hf
    (hf'.trans (mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg p.d)))
  have hf₀ : 0 < f := hf
  exact he' p.d p.T (J*f*√p.d) k f hd hd' hT (upper p) hk hk' hf hf' (by positivity) ha' hm

theorem warm (hv : IsRepulsive v) (hi : 0 < strength v)
    (he : 0 < e₀) (he' : e₀ < 1) (hρ : 0 < ρ) :
    ∃ d₀ a : ℝ, 0 < d₀ ∧ 0 < a ∧ ∀ p : Scale ρ, p.d ≤ d₀ → Earn v e₀ p.d p.T a := by
  obtain ⟨A,κ,hA,hκ,h⟩ := bound hv hi he he' hρ
  obtain ⟨d₁,h₁,hf⟩ := Bundles.count (one_div_pos.mpr critical_pos) hκ
  have ha := one_pos.trans_le hA
  have hp := Real.pi_pos
  obtain ⟨d₂,h₂,hs⟩ := Channel.dilute_iff.mp h
  refine ⟨min d₁ d₂,κ/2/(11520*A*Real.pi^2),by positivity,by positivity,?_⟩
  intro p hd'
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd'
  obtain ⟨f,hf₀,hu,hl⟩ := hf p.pos hd₁ p.hot (upper p)
  have hc := hs p hd₂ f hf₀ hu
  unfold Earn at *
  filter_upwards [hc,eventually_gt_atTop (0:ℝ)] with L hh hL n hn
  exact (hh n hn).tighten hL (mul_le_mul_of_nonneg_right (Bundles.amplitude ha p.pos hl) p.pos.le)

end Bulk.Atoll
