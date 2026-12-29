module

public import Bulk.BundlesMark
public import Bulk.JunctionBoxes

/-! # Simultaneous availability prior to screening -/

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
open Porch

set_option maxHeartbeats 600000 in
theorem candidates (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ B θ ζ δ A X₀ : ℝ, 1 ≤ B ∧ 0 < θ ∧ 0 < ζ ∧ 0 < δ ∧ δ ≤ 1 ∧ 4 ≤ A ∧ 2*A ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∃ H : ℝ, 0 < H ∧
    ∀ (c : ℕ) (y₀ : ℝ), 0 < y₀ → ∃ J D κ d₀ : ℝ, 0 < J ∧ 0 < D ∧ 0 < κ ∧ 0 < d₀ ∧
    ∀ (d T : ℝ) (k f : ℕ), 0 < d → d ≤ d₀ → B*d ≤ T → (√T)^3 ≤ θ*d →
      (k+1:ℕ)*(1/T)*d ≤ δ → 1 ≤ f → (f:ℝ)*T ≤ κ*√d →
      J*f*√d ≤ 1 ∧ Junction.Funds hv d T A X H (D*f) (J*f*√d) ζ (2*y₀) (4*(c*f)) k := by
  obtain ⟨B,d₀,θ,ζ,δ,A,x,c₀,X₀,hB,h₀,hθ,hζ,hδ,hA,hx,hc,hX₀,h⟩ := Gate.bound hv hi
  have ha : 0 < A := by linarith
  refine ⟨B,θ,ζ,min δ 1,A,X₀,hB,hθ,hζ,by positivity,min_le_right ..,hA,hX₀,?_⟩
  intro X hX
  obtain ⟨H,u,hH,hu,he⟩ := h X hX
  refine ⟨H,hH,?_⟩
  intro c y₀ hy₀
  let P := Road.packing (3*X) A*(2*y₀)
  have hP : 0 < P := mul_pos (Road.packing_pos (by linarith) ha) (by positivity)
  let y := max ((4*c:ℕ):ℝ) (4+(P+10))
  have hy : 4+(P+10) ≤ y := le_max_right ..
  have hy' : 0 < y := by linarith
  obtain ⟨J,D,κ,C,hJ,hD,hκ,hJκ,hprice⟩ := marked hx hy' hu ha hζ (le_max_left ..)
  obtain ⟨d₂,h₂,hdil⟩ := Road.dilute hθ hJ hc (show 0 < P+10 by positivity)
  refine ⟨J,D,κ,min d₀ d₂,hJ,hD,hκ,by positivity,?_⟩
  intro d T k f hd hd' hT ht hk hf hf'
  obtain ⟨hd₀,hd₂⟩ := le_min_iff.mp hd'
  obtain ⟨hk₀,hk₁⟩ := le_min_iff.mp hk
  have hdt : d ≤ T := (le_mul_of_one_le_left hd.le hB).trans hT
  have ht₀ := hd.trans_le hdt
  obtain ⟨_,_,hh⟩ := hdil hd hd₂ ht₀ ht hk₁
  obtain ⟨hj,hk'⟩ := Bundles.rate hd hdt hk₁ hJκ hJ hf'
  have hyf : 4+(P+10) ≤ y*f := hy.trans (le_mul_of_one_le_right hy'.le (by exact_mod_cast hf))
  have hf₀ : 0 < f := hf
  refine ⟨hj,?_⟩
  unfold Junction.Funds
  filter_upwards [he d T k hd hd₀ hT ht hk₀,eventually_ge_atTop (1/√d)] with L hl hl'
  intro hL n m O b r hn hn' hm hb hb' hb₃ hr ho ho'
  have ha₀ : 1/√d ≤ A/√d := by gcongr;linarith
  have hX' : 2*(A/√d) ≤ X/√d := by
    rw [← mul_div_assoc];exact div_le_div_of_nonneg_right (hX₀.trans hX) (by positivity)
  have ha' : 0 < X/√d := lt_of_lt_of_le (by positivity) hX'
  have hg : 3*(A/√d)+b ≤ 2*(X/√d) := by linarith
  have hr' : 3*r ≤ 2*(X/√d) := by linarith
  filter_upwards [hl hL ht₀ n m O b r hn hn' hm hb hb' hb₃ hr' ho ho',
    Road.lower hv hL ht₀ n] with j hq hu'
  have hp := Road.average hv hL T ho ha' hm hb (hb'.trans ha₀) (hb'.trans hl') hr hg ha₀
    (by positivity) hj hk' (hprice hd hf (dilute_factor hd hdt hf') hb hb₃ m) hyf n j (tick T j) H
  rw [show 2*(x/2*(m/√d)) = x*(m/√d) by ring] at hp
  exact Road.absorb hm (hh m) hp hq hu'

end Bulk.Bundles
