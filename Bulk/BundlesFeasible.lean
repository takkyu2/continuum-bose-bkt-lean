module

public import Bulk.BundlesBudget
public import Bulk.JunctionFeasible

/-! # The screened bridge construction at every sufficiently fine mesh -/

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

lemma Budget.reject (h : Budget s C θ H q y₀ D ζ ε ξ μ κ c) (f : ℕ) :
    2*ξ*(D*f) ≤ ((c*f:ℕ):ℝ)*Real.exp (-(2*y₀)) := by
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h.loss (show 0 ≤ (f:ℝ) by positivity)]

lemma feasible (hv : IsRepulsive v) (hc : Guard v C R) (hd : 0 < d)
    (hT : d ≤ T) (ht : (√T)^3 ≤ θ*d) (hf : (f:ℝ)*T ≤ κ*√d)
    (h₁ : ((k+1:ℕ):ℝ)*(1/T)*d ≤ 1)
    (hL : 2*√(1+((k+1:ℕ):ℝ)*(1/T)) < L) (hr : R ≤ r)
    (hW : 1 ≤ W₀) (hs : s ≤ W₀) (hw : Canal.rate W₀ ≤ portion s)
    (he : r = W₀*√(((k+1:ℕ):ℝ)*(1/T))) (hb : 0 < b) (hbl : b ≤ L)
    (hb₃ : d*b^3 = ζ) (hD : 0 < D)
    (hh : Tune c s C θ H q y₀) (h : Budget s C θ H q y₀ D ζ ε ξ μ κ c) :
    Screening.Ready v C R L T r s θ H b (μ/√d) (D*f) ε ξ q k := by
  have hT' := hd.trans_le hT
  have hm := h.radius
  filter_upwards [Porch.fine T] with j hj a ha
  have hdur : duration (Porch.tick T j) a = ((k+1:ℕ):ℝ)*(1/T) := by
    rw [Cabin.total ha,Porch.tick_full]
  refine ⟨⟨hv.measurable,hc,Porch.tick_pos hT' j,by linarith,?_,hr,?_,?_,
    W₀,zero_le_one.trans hW,hw,by rw [hdur];exact he⟩,by positivity,by linarith,by positivity,
    h.pos,h.lo,h.hi,hh.q_pos,hh.half,?_,h.fee⟩
  · rw [hdur];exact hL
  · rw [Porch.tick_full];exact Cabin.count hT' hd ht h₁
  · rw [hdur,he];gcongr
  rw [hdur,Porch.tick_full,show Hearth.capacity (D*f) = Hearth.capacity D*f by
    unfold Hearth.capacity;ring]
  exact (mul_le_mul_of_nonneg_left (quota hd hT hf hb hb₃ hm (Hearth.capacity_pos hD) h₁ h.mult)
    (inflation_pos ..).le).trans h.mean

end Bulk.Bundles
