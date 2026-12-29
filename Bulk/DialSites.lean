module

public import Bulk.DialBeat

/-! # Terminal rows reachable across the periodic seam -/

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
variable {θ ζ y₀ J W₀ : ℝ}
open Bulk.Cubic
variable {P Q : ℝ} {o w₀ : Space}
variable [NeZero g] {u₁ u₂ : Vertex g} {e : Edge g}


omit [NeZero g] in
lemma Grid.sites (h : Grid g L B P) (ht : 45*B ≤ t) :
    Sites L B t (region g 1) (Avenue.center P) := by
  have hp := h.pos.trans_le h.lo
  have hl : 0 < L := by linarith [h.large,h.pos]
  have hw : 10*P*((g:ℝ)^1) ≤ L := by rw [pow_one,h.fits]
  refine ⟨?_,?_,ht⟩
  · intro z hz w hw' x hx hy
    have he := Avenue.sites hp hl hw (le_refl (45*P))
    apply he.unique z hz w hw' x <;> unfold Near at hx hy ⊢ <;> linarith only [hx,hy,h.lo]
  intro z _ d
  have hh := Choice.torusNorm_le L (Avenue.center P (Route.target z d)-Avenue.center P z) 0
  rw [period_zero,add_zero] at hh
  refine hh.trans ?_
  rcases d with _|d
  · simp only [Route.target,sub_self,norm_zero];linarith [h.pos]
  have he : ‖Avenue.center P (Route.target z (some d))-Avenue.center P z‖^2 = (10*P)^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    cases d <;>
      simp [Route.target,Block.step,atLine,Avenue.center,coord,Real.norm_eq_abs,sq_abs] <;> ring
  refine le_trans (b:=10*P) ?_ (by linarith only [h.hi])
  exact le_of_sq_le_sq he.le (by positivity)

lemma Grid.close (h : Grid g L B P) (z : Space) (e : Edge g) (b : Bool)
    (hx : torusNorm L (x-site P e.1) < 2*B)
    (hy : torusNorm L (y-site P (Choice.endOf e b)) < 23*B) :
    torusNorm L (y-x) ≤ 45*B ∧ cost L z x y =
      -cost L z (site P e.1) x + Choice.point z (cellStep e.2 b)/g +
        cost L z (site P (Choice.endOf e b)) y := by
  have hn := h.length e b
  have hh : torusNorm L (y-site P e.1) ≤ 43*B := by
    linarith only [hy,hn,triangle L y (site P (Choice.endOf e b)) (site P e.1)]
  constructor
  · rw [Choice.torusNorm_sub_comm] at hx
    linarith only [hx,hh,triangle L y (site P e.1) x]
  have ht : 4*(43*B) < L := by linarith only [h.pos,h.large]
  have hl : 0 < L := by linarith only [h.pos,h.large]
  rw [Dial.step hl z (hx.le.trans (show 2*B ≤ 43*B by linarith only [h.pos])) hh ht,
    Dial.step hl z (hn.trans (show 20*B ≤ 43*B by linarith only [h.pos])) hh ht,h.angular]
  ring

end Bulk.Dial
