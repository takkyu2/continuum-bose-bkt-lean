module

public import Bulk.LobbyDilute

/-! # The geometric loss can be fixed before the mark intensity -/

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


lemma adjust (hκ : 0 < κ₀) (hζ : 0 < ζ) (H : ℝ) :
    ∃ H' ζ' : ℝ, H ≤ H' ∧ 0 < H' ∧ 0 < ζ' ∧ ζ' ≤ ζ ∧
      64*ζ' + H'⁻¹ ≤ gain κ₀/4 := by
  have hg := gain_pos hκ
  let H' := max H (8/gain κ₀)
  let ζ' := min ζ (gain κ₀/512)
  have hH : 0 < H' := by unfold H';positivity
  refine ⟨H',ζ',le_max_left ..,hH,by unfold ζ';positivity,min_le_left ..,?_⟩
  have hh : H'⁻¹ ≤ gain κ₀/8 := by
    rw [inv_le_iff_one_le_mul₀ hH]
    linarith [ (div_le_iff₀ hg).mp (show 8/gain κ₀ ≤ H' from le_max_right ..)]
  linarith [show ζ' ≤ gain κ₀/512 from min_le_right ..]

end Bulk.Lobby
