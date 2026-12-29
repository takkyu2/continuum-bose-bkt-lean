module

public import Bulk.DialGrid

/-! # Geometric and angular sizes of one oriented edge -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dial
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
open Bulk.Cubic
variable {P Q : ℝ} {o w₀ : Space}
variable [NeZero g] {u₁ u₂ : Vertex g} {e : Edge g}


lemma period_length (hp : 0 < P) (d : Dir) (b : Bool) :
    ‖period (10*P) (cellStep d b)‖ ≤ 10*P := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  cases b <;> cases d <;>
    simp [period_apply,cellStep,Real.norm_eq_abs,abs_of_pos hp] <;> nlinarith

structure Grid (g : ℕ) (L B P : ℝ) : Prop where
  pos : 0 < B
  lo : B ≤ P
  hi : P ≤ 2*B
  fits : 10*P*g = L
  large : 180*B < L

lemma Grid.length (h : Grid g L B P) (e : Edge g) (b : Bool) :
    torusNorm L (site P (Choice.endOf e b)-site P e.1) ≤ 20*B := by
  obtain ⟨w,hw⟩ := site_shift h.fits e b
  refine (Choice.torusNorm_le L _ w).trans ?_
  rw [hw]
  exact (period_length (h.pos.trans_le h.lo) _ _).trans (by linarith only [h.hi])

lemma Grid.angular (h : Grid g L B P) (z : Space) (e : Edge g) (b : Bool) :
    cost L z (site P e.1) (site P (Choice.endOf e b)) = Choice.point z (cellStep e.2 b)/g := by
  obtain ⟨w,hw⟩ := site_shift h.fits e b
  have hp := h.pos.trans_le h.lo
  have hh := period_length hp e.2 b
  have hl : 0 < L := by linarith [h.large,h.pos]
  rw [cost,direct hl _ w (by rw [hw];linarith only [hh,h.large,h.hi,h.pos]),hw]
  simp only [read,period_apply,Choice.point,← h.fits]
  field_simp

end Bulk.Dial
