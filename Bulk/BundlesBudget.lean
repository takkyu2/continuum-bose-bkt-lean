module

public import Bulk.BundlesPrice

/-! # Uniform choice of the fee cutoff and the two length scales -/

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

lemma small_charge (hζ : 0 < ζ) (hD : 0 < D) (hκ : 0 < κ) (hB : 0 < B) :
    ∃ μ a : ℝ, 0 < μ ∧ 0 < a ∧ a ≤ κ ∧ charge D ζ μ a ≤ B := by
  have hk := Packing.K_pos
  let μ := B/2/(27648*Packing.K/ζ)
  have hm : 0 < μ := by unfold μ;positivity
  let E := 12*Packing.K*D + Packing.K*D/μ^2
  have he : 0 < E := by unfold E;positivity
  refine ⟨μ,min κ (B/2/E),hm,by positivity,min_le_left ..,?_⟩
  have h₁ : (27648*Packing.K/ζ)*μ = B/2 := by unfold μ;field_simp
  have h₂ := (le_div_iff₀' he).mp (min_le_right κ (B/2/E))
  unfold charge
  rw [h₁]
  exact (add_le_add le_rfl h₂).trans (add_halves _).le

structure Budget (s C θ H q y D ζ ε ξ μ κ : ℝ) (c : ℕ) : Prop where
  pos : 0 < ε
  lo : 0 < ξ
  hi : ξ ≤ 1
  radius : 0 < μ
  mult : 0 < κ
  loss : 2*ξ*D ≤ (c:ℝ)*Real.exp (-(2*y))
  fee : C*Kiln.factor s C θ H * ε ≤ Activity.allowance q
  mean : inflation s C θ H * (charge (Hearth.capacity D) ζ μ κ * 4) ≤ ε*(ξ/2)

lemma budget (ht : Tune c s C θ H q y₀) (hc : 0 < C) (hζ : 0 < ζ) (hD : 0 < D)
    (hκ : 0 < κ) : ∃ ε ξ μ a : ℝ, a ≤ κ ∧ Budget s C θ H q y₀ D ζ ε ξ μ a c := by
  have hA := Activity.allowance_pos ht.q_pos
  have hf := Kiln.factor_pos s C θ H
  have hi := inflation_pos s C θ H
  have hn : (0:ℝ) < c := by exact_mod_cast ht.count
  let ε := Activity.allowance q/(C*Kiln.factor s C θ H)
  let ξ := min 1 ((c:ℝ)*Real.exp (-(2*y₀))/(2*D))
  have hε : 0 < ε := by unfold ε;positivity
  have hξ : 0 < ξ := by unfold ξ;positivity
  obtain ⟨μ,a,hm,ha,ha',h⟩ := small_charge hζ (Hearth.capacity_pos hD) hκ
    (show 0 < ε*(ξ/2)/(inflation s C θ H*4) by positivity)
  refine ⟨ε,ξ,μ,a,ha',hε,hξ,min_le_left ..,hm,ha,?_,?_,?_⟩
  · have h₁ := (le_div_iff₀ (by positivity : (0:ℝ) < 2*D)).mp
      (show ξ ≤ (c:ℝ)*Real.exp (-(2*y₀))/(2*D) from min_le_right ..)
    linarith only [h₁]
  · exact (le_div_iff₀' (mul_pos hc hf)).mp (le_refl ε)
  rw [le_div_iff₀' (by positivity)] at h
  linarith only [h]

end Bulk.Bundles
