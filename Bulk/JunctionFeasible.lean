module

public import Bulk.JunctionLength
public import Bulk.JunctionSpace

/-! # Uniform validity of the positive expansion on all fine time meshes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Junction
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
variable {θ ζ y J W₀ : ℝ}


lemma feasible (hv : IsRepulsive v) (hc : Guard v C R) (hd : 0 < d)
    (hT : 0 < T) (ht : (√T)^3 ≤ θ*d)
    (h₁ : ((k+1:ℕ):ℝ)*(1/T)*d ≤ 1)
    (hL : 2*√(1+((k+1:ℕ):ℝ)*(1/T)) < L) (hr : R ≤ r)
    (hW : 1 ≤ W₀) (hs : s ≤ W₀) (hw : Canal.rate W₀ ≤ portion s)
    (he : r = W₀*√(((k+1:ℕ):ℝ)*(1/T))) (hb : 0 < b) (hD : 1 ≤ D)
    (hq : 0 < q) (hq' : q ≤ 1/2)
    (hsmall : Inward.rate C (inflation s C θ H) (b/3) (1/T) (((k+1:ℕ):ℝ)*(1/T)) ≤
      Haven.price q D) : Feasible v C R L T r s θ H b q D k := by
  unfold Feasible
  filter_upwards [Porch.fine T] with j hj a ha
  have hdur : duration (Porch.tick T j) a = ((k+1:ℕ):ℝ)*(1/T) := by
    rw [Cabin.total ha,Porch.tick_full]
  refine ⟨⟨hv.measurable,hc,Porch.tick_pos hT j,by linarith,?_,hr,?_,?_,
    W₀,zero_le_one.trans hW,hw,by rw [hdur];exact he⟩,by positivity,hq,hq',hD,?_⟩
  · rw [hdur];exact hL
  · rw [Porch.tick_full];exact Cabin.count hT hd ht h₁
  · rw [hdur,he];gcongr
  rw [hdur,Porch.tick_full];exact hsmall

end Bulk.Junction
