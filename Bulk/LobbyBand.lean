module

public import Bulk.LobbyAdjust

/-! # Selecting the thermal band and the mark intensity -/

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
set_option maxHeartbeats 500000 in
theorem band (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ B θ η d₀ : ℝ, 1 ≤ B ∧ 0 < θ ∧ 0 < η ∧ 0 < d₀ ∧
      ∀ d T : ℝ, 0 < d → d ≤ d₀ → B*d ≤ T → (√T)^3 ≤ θ*d → Lobby.Earn v d T η := by
  obtain ⟨C,R,hc⟩ := Inward.guard hv
  obtain ⟨B,θ,ζ,δ,A,X₀,hB,hθ,hζ,hδ,hδ',hA,hX₀,he⟩ := Road.bound hv hi
  have ha : 0 < A := by linarith
  obtain ⟨W₀,hW,hs,hw⟩ := Cabin.enough (reach A δ)
  let X := max X₀ (5*W₀+3*A)
  have hx₀ : X₀ ≤ X := le_max_left ..
  have hx₁ : 5*W₀+3*A ≤ X := le_max_right ..
  have hx : A ≤ X := by linarith
  obtain ⟨H,hH,h⟩ := he X hx₀
  obtain ⟨κ₀,hκ,htune⟩ := Lobby.tune
  obtain ⟨H',ζ',h₁,h₂,h₃,h₄,h₅⟩ := adjust hκ hζ H
  obtain ⟨c,q,y,hh⟩ := htune (reach A δ) C θ H'
  have hp := Road.packing_pos (show 0 < 3*X by linarith) ha
  obtain ⟨J,D,d₁,hJ,hD,hd₁,hmarks⟩ := h c _ (mul_pos hp hh.y_pos)
  obtain ⟨d₂,hd₂,he'⟩ := Lobby.dilute hv hc hθ h₃ hδ hδ' hh hκ (by linarith) hx
    (by linarith : 5*W₀+3*A ≤ 2*X) hW hs hw hD h₂ h₅ hJ
  refine ⟨max B (2/δ),θ,fraction κ₀ A J,min (min d₁ d₂) ((1/ζ)^2),
    hB.trans (le_max_left ..),hθ,fraction_pos hκ ha hJ,by positivity,?_⟩
  intro d T hd hd' hT ht
  obtain ⟨hm,hl⟩ := le_min_iff.mp hd'
  have hT₁ : B*d ≤ T := (mul_le_mul_of_nonneg_right (le_max_left ..) hd.le).trans hT
  have hT₂ : (2/δ)*d ≤ T := (mul_le_mul_of_nonneg_right (le_max_right ..) hd.le).trans hT
  have hT₃ := lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le hB) hd) hT₁
  obtain ⟨k,hk,hk'⟩ := length hd hδ hT₂
  obtain ⟨ha',hh'⟩ := hmarks d T k hd (le_min_iff.mp hm).1 hT₁ ht hk'
  exact he' d T k hd (le_min_iff.mp hm).2 hT₃ ht hk hk' ha'
    (funds hh' hd hl hζ h₁ h₄ (by positivity) ha')

end Bulk.Lobby
