module

public import Bulk.CountedMoment

/-! # Paying for the diagonal with the size of the box -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Counted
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
open Walk Tally
open BoseGas2D.Gas (orbit)
variable {x₀ y₀ U₀ w₀ : ℝ}


lemma quadratic {N a z x l : ℝ} (ha : 0 < a) (hz : 0 < z) (hn : 0 ≤ N)
    (hl : 0 ≤ l) (hx : z*a*N ≤ x) (hn' : 2 ≤ z^2*N*a) :
    N*a + a^2 * (N*(z^2/2*N+l)) ≤ (x+a/z*l)^2 := by
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (add_le_add hx (le_refl (a/z*l))) 2)
  have h₁ : N*a+ a^2*(N*(z^2/2*N)) ≤ (z*a*N)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hn' (show 0 ≤ N*a by positivity)]
  have h₂ : z*a*N*(a/z*l) = a^2*N*l := by field_simp
  rw [add_sq]
  linarith only [h₁,h₂,sq_nonneg (a/z*l),show 0 ≤ a^2*N*l by positivity]

lemma expected (ha : 0 < α) (ha' : α ≤ 1) (hz : 0 < w₀) (hx : w₀*α*n ≤ x₀)
    (hn : 2 ≤ w₀^2*n*α) (π : Perm (Fin n)) :
    avg (markWeight α) (fun W => score W π) ≤ x₀ + α/w₀*labels (w₀^2/2*n) π := by
  have he := moment (Sail.law ha.le ha') π
  have hf := loss π (w₀^2/2*n) (by positivity)
  have hv := he.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hf (sq_nonneg _))).trans
    (quadratic ha hz (by positivity) (labels_nn ..) hx hn))
  exact le_of_sq_le_sq hv (add_nonneg ((by positivity : 0 ≤ w₀*α*n).trans hx)
    (mul_nonneg (by positivity) (labels_nn ..)))

end Bulk.Counted
