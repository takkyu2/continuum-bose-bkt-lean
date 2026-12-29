module

public import Bulk.CountedScore

/-! # A density-independent fraction of true cycle labels on each sufficiently fine mesh -/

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


lemma clear (ha : 0 < α) (hw : 0 < w₀) (hx : w₀*α*n ≤ x₀)
    (he : ENNReal.ofReal x₀*U ≤ (ENNReal.ofReal (α/w₀)*ENNReal.ofReal n)*V) :
    ENNReal.ofReal (w₀^2/2*n)*U ≤ ENNReal.ofReal n*V := by
  have hα : 0 < α/w₀ := by positivity
  have h₁ : α/w₀*(w₀^2/2*n) ≤ x₀ := by
    refine le_trans (b:=w₀*α*n/2) ?_ ((half_le_self (by positivity)).trans hx)
    exact le_of_eq (by field_simp)
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hα).ne'
    ENNReal.ofReal_ne_top).mp ?_
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul hα.le]
  exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₁) _).trans he

lemma step [Nonempty (Fin n)] (hv : IsRepulsive v) (hL : 0 < L)
    (ha : 0 < α) (ha' : α ≤ 1) (hw : 0 < w₀)
    (hx : w₀*α*n ≤ p*vol g f) (hn : 2 ≤ w₀^2*n*α)
    (hz : sample hv hL T n j (fun _ _ => 1) ≠ ∞)
    (hi : let z := sample hv hL T n j (fun _ _ => 1)
          z*wanted g p f ≤ mean hv hL T α (n:=n) (j:=j)
           (fun W π _ => ENNReal.ofReal (Tally.score W π)) + ENNReal.ofReal (p*vol g f)*z) :
    ENNReal.ofReal (w₀^2/2*n)*sample hv hL T n j (fun _ _ => 1) ≤
      ENNReal.ofReal n*sample hv hL T n j (fun π _ => giant (w₀^2/2*n) π) := by
  exact clear ha hw hx (Walk.cancel g p f hz
    (hi.trans (add_le_add (score_le hv hL T ha ha' hw hx hn j) le_rfl)))

end Bulk.Counted
