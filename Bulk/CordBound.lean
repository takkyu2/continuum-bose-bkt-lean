module

public import Bulk.CordDilute

/-! # Arbitrarily many fixed bundles at a common thermal threshold -/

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
open Junction


set_option maxHeartbeats 500000 in
theorem bound (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ B θ A : ℝ, 1 ≤ B ∧ 0 < θ ∧ 1 ≤ A ∧ ∀ f : ℕ, 1 ≤ f → ∃ d₀ : ℝ, 0 < d₀ ∧
      ∀ d T : ℝ, 0 < d → d ≤ d₀ → B*d ≤ T → (√T)^3 ≤ θ*d →
        Cord.Earn v d T (amplitude (A/√d) d T f) := by
  obtain ⟨C,R,hc⟩ := Inward.guard hv
  obtain ⟨B,θ,ζ,δ,A,X₀,hB,hθ,hζ,hδ,hδ',hA,hX₀,he⟩ := Road.bound hv hi
  have ha : 0 < A := by linarith
  obtain ⟨W₀,hW,hs,hw⟩ := Cabin.enough (reach A δ)
  let X := max X₀ (5*W₀+3*A)
  have hx₀ : X₀ ≤ X := le_max_left ..
  have hx₁ : 5*W₀+3*A ≤ X := le_max_right ..
  have hx : A ≤ X := by linarith
  obtain ⟨H,hH,h⟩ := he X hx₀
  refine ⟨max B (2/δ),θ,A,hB.trans (le_max_left ..),hθ,by linarith,?_⟩
  intro f hf
  obtain ⟨c,q,y,hh⟩ := Cord.tune (reach A δ) C θ H f
  have hp := Road.packing_pos (show 0 < 3*X by linarith) ha
  obtain ⟨J,D,d₁,hJ,hD,h₁,hmarks⟩ := h c _ (mul_pos hp hh.y_pos)
  obtain ⟨d₂,h₂,he'⟩ := Cord.dilute hv hc hθ hζ hδ hδ' hh hf (by linarith) hx
    (by linarith : 5*W₀+3*A ≤ 2*X) hW hs hw hD
  refine ⟨min d₁ d₂,by positivity,?_⟩
  intro d T hd hd' hT ht
  have hT₁ : B*d ≤ T := (mul_le_mul_of_nonneg_right (le_max_left ..) hd.le).trans hT
  have hT₂ : (2/δ)*d ≤ T := (mul_le_mul_of_nonneg_right (le_max_right ..) hd.le).trans hT
  have hT₃ := lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le hB) hd) hT₁
  obtain ⟨k,hk,hk'⟩ := length hd hδ hT₂
  obtain ⟨ha',hm⟩ := hmarks d T k hd (le_min_iff.mp hd').1 hT₁ ht hk'
  exact he' d T (J*√d) k hd (le_min_iff.mp hd').2 hT₃ ht hk hk' (by positivity) ha' hm

end Bulk.Cord
