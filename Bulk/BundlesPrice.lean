module

public import Bulk.BundlesTune

/-! # Scaling of contact costs for a growing number of selected paths -/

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

lemma dilute_factor (hd : 0 < d) (hT : d ≤ T) (h : (f:ℝ)*T ≤ κ*√d) :
    (f:ℝ)*√d ≤ κ := by
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hd)
  rw [mul_assoc,← sq,Real.sq_sqrt hd.le]
  exact (mul_le_mul_of_nonneg_left hT (by positivity)).trans h

def charge (D ζ μ κ : ℝ) := (27648*Packing.K/ζ)*μ +
  (12*Packing.K*D + Packing.K*D/μ^2)*κ

lemma price (hd : 0 < d) (hT : d ≤ T) (hf : (f:ℝ)*T ≤ κ*√d)
    (hb : 0 < b) (hb₃ : d*b^3 = ζ) (hm : 0 < μ) (hD : 0 < D) :
    Forge.price (1/T) (b/3) (μ/√d) (D*f) ≤ charge D ζ μ κ*√d := by
  have hk := Packing.K_pos
  have ht := hd.trans_le hT
  have hb' : 1024*Packing.K/(b/3)^3*(μ/√d) = (27648*Packing.K/ζ)*μ*√d := by
    rw [← hb₃]
    field_simp
    rw [Real.sq_sqrt hd.le]
    ring
  have hd' : D*f*Packing.K/(μ/√d)^2 = Packing.K*D/μ^2*(f*√d)*√d := by
    field_simp
  have h₁ := mul_le_mul_of_nonneg_left hf (show 0 ≤ 12*Packing.K*D by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (dilute_factor hd hT hf)
    (show 0 ≤ Packing.K*D/μ^2 by positivity)
  unfold Forge.price Forge.scale charge
  rw [hb',hd',one_div,div_inv_eq_mul]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg d)]

lemma quota (hd : 0 < d) (hT : d ≤ T) (hf : (f:ℝ)*T ≤ κ*√d)
    (hb : 0 < b) (hb₃ : d*b^3 = ζ) (hm : 0 < μ) (hD : 0 < D)
    (ht : t*d ≤ 1) (hk : 0 < κ) :
    Forge.quota (b/3) (μ/√d) (D*f) (1/T) t ≤ charge D ζ μ κ * 4 := by
  have hz : 0 < ζ := hb₃ ▸ (show 0 < d*b^3 by positivity)
  have hq : 0 ≤ charge D ζ μ κ := by have := Packing.K_pos; unfold charge;positivity
  have h₁ : √d*√t ≤ 1 := by
    rw [← Real.sqrt_mul hd.le,mul_comm]
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using ht⟩
  refine (mul_le_mul_of_nonneg_right (price hd hT hf hb hb₃ hm hD)
    (show 0 ≤ 4*√t by positivity)).trans ?_
  rw [show charge D ζ μ κ*√d*(4*√t) = charge D ζ μ κ*4*(√d*√t) by ring]
  exact mul_le_of_le_one_right (by positivity) h₁

end Bulk.Bundles
