module

public import Bulk.LobbyFunds
public import Bulk.LobbyTune
public import Bulk.CordGrid

/-! # The zero momentum population in all sufficiently large boxes -/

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


def Earn (v : Space → ℝ≥0∞) (d T a : ℝ) :=
  ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, d*L^3/2 ≤ (n+1:ℝ) → (n+1:ℝ) ≤ d*L^3 →
    a * (n+1:ℝ) ≤ spatialMoment v L T n 0

set_option maxHeartbeats 500000 in
lemma boxes (hv : IsRepulsive v) (hT : 0 < T) (hd : 0 < d)
    (hh : Adjust c s C θ H q y₀ κ₀) (hκ : 0 < κ₀)
    (ha : 1 ≤ A) (hx : A ≤ X) (ht : 45*(A/√d) ≤ s*√(((k+1:ℕ):ℝ)*(1/T)))
    (hJ : 0 < J) (hα' : J*√d ≤ 1) (hr₀ : 0 < r)
    (hb : 0 < b) (hb' : b ≤ 1/√d) (hb₃ : d*b^3 = ζ)
    (hr : 5*r+3*(A/√d) ≤ 2*(X/√d))
    (hH : 0 < H) (hD : 0 ≤ D) (hk : ((k+1:ℕ):ℝ)*(1/T)*d ≤ 1)
    (hζ : 64*ζ + H⁻¹ ≤ gain κ₀/4)
    (hc : ∀ L, 2*√(1+((k+1:ℕ):ℝ)*(1/T)) < L →
      Feasible v C R L T r s θ H b q (Arcade.limit D) k)
    (he : Junction.Funds hv d T A X H D (J*√d) ζ y₀ c k) :
    Earn v d T (fraction κ₀ A J) := by
  obtain ⟨p,g₀,η,ε,hm,hγ,hmk⟩ := hh.setup
  have ha₀ := zero_lt_one.trans_le ha
  unfold Earn
  unfold Junction.Funds at he
  filter_upwards [he,eventually_gt_atTop (0:ℝ),eventually_gt_atTop (180*(A/√d)),
    eventually_ge_atTop (10*(A/√d)*((g₀:ℝ)+1)),eventually_gt_atTop (2*√(1+((k+1:ℕ):ℝ)*(1/T))),
    eventually_ge_atTop r] with L h hL hl₁ hl₂ hl₃ hl₄ n h₁ h₂
  obtain ⟨g,inst,P,hG,hg,_⟩ := Cord.grid (by positivity) hl₁ hl₂
  have hn : ((n+1:ℕ):ℝ) ≤ d*L^3 := by push_cast;exact h₂
  rw [← Nat.cast_add_one]
  refine Lobby.bound hG hd hκ ha₀ hJ hn (net hG hT hd hb hH hn hk hb₃ hζ ?_)
  refine balance (u:=1/√d) hv hL hT hG (div_le_div_of_nonneg_right hx (by positivity))
    (by positivity) hα' hh.y_pos ?_ (hc L hl₃) ht hr₀ hl₄
    (div_le_div_of_nonneg_right ha (by positivity)) hH hD hb hm hκ (hmk g hg) hγ
  rw [Junction.packing hd ha₀]
  intro m O h₃ ho
  exact h hL (n+1) m O b r (by push_cast;exact h₁) hn h₃ hb hb' hb₃ hr ho

end Bulk.Lobby
