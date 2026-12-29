module

public import Bulk.AtollGate
public import Bulk.BundlesCandidates
public import Bulk.CordFloor

/-! # Marked segments with an explicit particle-number band -/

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


def Funds (hv : IsRepulsive v) (e₀ d T A X H D α ζ y : ℝ) (c k : ℕ) :=
  ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (n m : ℕ) (O : Fin m → Space) (b r : ℝ),
    Cape.Band d T e₀ L n → 0 < m → 0 < b → b ≤ 1/√d → d*b^3 = ζ →
    5*r+3*(A/√d) ≤ 2*(X/√d) → Cane.Separated L (X/√d) O →
    (∀ i, Metric.ball (O i) (A/√d) ⊆ cell L) →
    ∀ᶠ j in atTop, sample hv hL T n j
      (Road.bill L (Porch.tick T j) (A/√d) r (1/√d) H b D c α O (k+1)) ≤
      fac (-(m*(Road.packing (3*X) A*y)))*sample hv hL T n j (fun _ _ => 1)

def Earn (v : Space → ℝ≥0∞) (e₀ d T a : ℝ) :=
  ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, Cape.Band d T e₀ L (n+1) → Cord.Strong v d L T a n

lemma upper (p : Scale ρ) : (√p.T)^3 ≤ (1/critical)*p.d := by
  rw [one_div,inv_mul_eq_div,le_div_iff₀ critical_pos,mul_comm]
  exact p.lo

lemma warmer (ρ : ℝ) : ∀ᶠ p : Scale ρ in Channel.dilute ρ, p.d ≤ p.T := by
  filter_upwards [Firth.cheap ρ le_rfl] with p h
  simpa using h.2

open Bundles (marked dilute_factor)

set_option maxHeartbeats 600000 in
theorem candidates (hv : IsRepulsive v) (hi : 0 < strength v)
    (he : 0 < e₀) (he' : e₀ < 1) (hρ : 0 < ρ) :
    ∃ ζ δ A X₀ : ℝ, 0 < ζ ∧ 0 < δ ∧ δ ≤ 1 ∧ 4 ≤ A ∧ 2*A ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∃ H : ℝ, 0 < H ∧
    ∀ (c : ℕ) (y₀ : ℝ), 0 < y₀ → ∃ J D κ : ℝ, 0 < J ∧ 0 < D ∧ 0 < κ ∧
    ∀ᶠ p : Scale ρ in Channel.dilute ρ, ∀ k f : ℕ,
      (k+1:ℕ)*(1/p.T)*p.d ≤ δ → 1 ≤ f → (f:ℝ)*p.T ≤ κ*√p.d →
      J*f*√p.d ≤ 1 ∧ Funds hv e₀ p.d p.T A X H (D*f) (J*f*√p.d) ζ (2*y₀) (4*(c*f)) k := by
  obtain ⟨ζ,δ,A,x,c₀,X₀,hζ,hδ,hδ',hA,hx,hc,hX₀,h⟩ := gate hv hi he he' hρ
  have ha : 0 < A := by linarith
  have hθ := one_div_pos.mpr critical_pos
  refine ⟨ζ,δ,A,X₀,hζ,hδ,hδ',hA,hX₀,?_⟩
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
  refine ⟨J,D,κ,hJ,hD,hκ,?_⟩
  filter_upwards [he,warmer ρ,(Channel.small_d ρ).eventually (ge_mem_nhds h₂)]
    with p hp hdt hd₂ k f hk hf hf'
  let d := p.d
  let T := p.T
  have hd : 0 < d := p.pos
  have ht₀ : 0 < T := p.hot
  have hk₁ := hk.trans hδ'
  obtain ⟨_,_,hh⟩ := hdil hd hd₂ ht₀ (upper p) hk₁
  obtain ⟨hj,hk'⟩ := Bundles.rate hd hdt hk₁ hJκ hJ hf'
  have hyf : 4+(P+10) ≤ y*f := hy.trans (le_mul_of_one_le_right hy'.le (by exact_mod_cast hf))
  have hf₀ : 0 < f := hf
  refine ⟨hj,?_⟩
  unfold Funds
  filter_upwards [hp k (by rw [← period];exact hk),eventually_ge_atTop (1/√d)] with L hl hl'
  intro hL n m O b r hn hm hb hb' hb₃ hr ho ho'
  have ha₀ : 1/√d ≤ A/√d := by gcongr;linarith
  have hX' : 2*(A/√d) ≤ X/√d := by
    rw [← mul_div_assoc];exact div_le_div_of_nonneg_right (hX₀.trans hX) (by positivity)
  have ha' : 0 < X/√d := lt_of_lt_of_le (by positivity) hX'
  have hg : 3*(A/√d)+b ≤ 2*(X/√d) := by linarith
  have hr' : 3*r ≤ 2*(X/√d) := by linarith
  filter_upwards [hl hL n m O b r hn hm hb hb' hb₃ hr' ho ho',
    Road.lower hv hL ht₀ n] with j hq hu'
  have hp := Road.average hv hL T ho ha' hm hb (hb'.trans ha₀) (hb'.trans hl') hr hg ha₀
    (by positivity) hj hk' (hprice hd hf (dilute_factor hd hdt hf') hb hb₃ m) hyf n j (tick T j) H
  rw [show 2*(x/2*(m/√d)) = x*(m/√d) by ring] at hp
  exact Road.absorb hm (hh m) hp hq hu'

end Bulk.Atoll
