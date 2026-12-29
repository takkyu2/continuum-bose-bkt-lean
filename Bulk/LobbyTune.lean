module

public import Bulk.LobbyFraction
public import Bulk.CordTune

/-! # Choosing a current threshold before all local estimates -/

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


structure Adjust (c : ℕ) (s C A H q y κ₀ : ℝ) : Prop where
  setup : ∃ (p g₀ : ℕ) (η ε : ℝ), Terms p c s C A H q η ε ∧
    Real.exp (-y) ≤ η^4 ∧ ∀ (g : ℕ) [NeZero g], g₀ ≤ g → Relay.CutBound g p η κ₀
  y_pos : 0 < y
  q_pos : 0 < q
  half : q ≤ 1/2

lemma tune : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ (s C A H : ℝ), ∃ (c : ℕ) (q y : ℝ),
    Adjust c s C A H q y κ₀ := by
  obtain ⟨p,η,κ₀,g₀,_,hp,hp',hk,he⟩ := Relay.cut_bound
  refine ⟨κ₀,hk,fun s C A H => ?_⟩
  let γ := η^4
  have hg : 0 < γ := pow_pos hp _
  have hm : share s C A H ≤ 1 := min_le_right ..
  let ε := η^4/2
  have hε : 0 < ε := by unfold ε;positivity
  obtain ⟨c,hc,ht⟩ := trials_exist p (half_pos (share_pos s C A H)) (by linarith) hε
  have hc₀ : (0:ℝ) < ((4*c:ℕ):ℝ) := by exact_mod_cast (show 0 < 4*c by omega)
  let q := min (1/2) (ε/(3*((4*c:ℕ):ℝ)))
  have hq : 0 < q := by unfold q;positivity
  have hq' : fine (4*c) q ≤ ENNReal.ofReal ε := by
    rw [fine,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hc₀.le]
    apply ENNReal.ofReal_le_ofReal
    have h₁ := (le_div_iff₀ (by positivity : (0:ℝ) < 3*((4*c:ℕ):ℝ))).mp
      (show q ≤ ε/(3*((4*c:ℕ):ℝ)) from min_le_right ..)
    linarith
  let y := 1/γ
  have hy : 0 < y := by unfold y;positivity
  have hy' : Real.exp (-y) ≤ γ := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp y) hg.le
    have h₂ : y*γ = 1 := by unfold y;field_simp
    nlinarith
  refine ⟨4*c,q,y,⟨p,g₀,η,ε,⟨hp.le,hp'.le,hε.le,ht,
    (add_le_add hq' le_rfl).trans ?_⟩,hy',he⟩,hy,hq,min_le_left ..⟩
  rw [← ENNReal.ofReal_add hε.le hε.le]
  exact (congrArg ENNReal.ofReal (add_halves _)).le

end Bulk.Lobby
