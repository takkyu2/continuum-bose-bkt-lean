module

public import Bulk.LobbyPass

/-! # A finite-volume inequality for the physical occupation number -/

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


def Balance (g n : ℕ) (κ₀ B T L α H b M : ℝ) (k : ℕ) :=
  ((g:ℝ)^3 * (((g:ℝ)^3-1) * (κ₀^2/4))) * (B^3 * Spread.vol 1) ≤
    2*(Atrium.count*α * (L^3*M) +
      ((n:ℝ) * (64*(b/3)^3) + H⁻¹ * (n * (((k+1:ℕ):ℝ) * (1/T)))) * (g:ℝ)^3)

lemma balance (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hG : Dial.Grid g L B P₀) (hx : B ≤ X) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hy : 0 < y₀)
    (he : Avenue.Available hv hL T B X r u H b D α (Road.packing (3*X) B*y₀) (n+1) c k)
    (hc : Feasible v C R L T r s A H b q (Arcade.limit D) k)
    (ht : 45*B ≤ s*√(((k+1:ℕ):ℝ)*(1/T))) (hr : 0 < r) (hl : r ≤ L)
    (hu : u ≤ B) (hH : 0 < H) (hD : 0 ≤ D) (hb' : 0 < b)
    (hm : Terms p c s C A H q η ε) (hκ : 0 < κ₀) (hb : Relay.CutBound g p η κ₀)
    (hγ : Real.exp (-y₀) ≤ η^4) :
    Balance g (n+1) κ₀ B T L α H b (spatialMoment v L T n 0) k := by
  have he' := Foyer.late hv hL hT hG hx ha ha' hy he hc ht hr hl hu hH hD hm hκ hb hγ
  have hm' := pass (n:=n) hv hL hT (a:=lowerScore g κ₀) (b:=Atrium.volume B)
    (c:=ENNReal.ofReal Atrium.count) (d:=ENNReal.ofReal α)
    (w:=Foyer.charge g (n+1) k T H (b/3))
    (by unfold lowerScore;finiteness) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top (by unfold Foyer.charge;finiteness) he'
  have hc₀ : 0 < Atrium.count := Road.packing_pos (by norm_num) zero_lt_one
  have hv₀ := Spread.vol_pos zero_lt_one
  have hp := hG.pos
  have hx := moment_nonneg hv hL hT n 0
  have hg : 1 ≤ g^3 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne g))
  unfold lowerScore Atrium.volume Foyer.charge Surf.V at hm'
  have hf := ENNReal.toReal_mono (by finiteness) hm'
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofNat] at hf
  rw [ENNReal.toReal_add
    (by finiteness) (by finiteness)] at hf
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity :
    0 ≤ κ₀^2/4),ENNReal.toReal_ofReal (by positivity : 0 ≤ B^3 * Spread.vol 1),
    ENNReal.toReal_ofReal hc₀.le,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal (pow_pos hL 3).le,
    ENNReal.toReal_ofReal hx,vertices,Nat.cast_sub hg,Nat.cast_pow,Nat.cast_one] at hf
  rw [ENNReal.toReal_ofReal (by positivity)] at hf
  exact hf

end Bulk.Lobby
