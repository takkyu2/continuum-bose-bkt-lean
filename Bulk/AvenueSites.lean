module

public import Bulk.AvenueFar

/-! # A common set of eligible sites at every block scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Avenue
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


lemma move (hb : 0 < B) (L : ℝ) (z : Point) (d : Way) :
    torusNorm L (center B (target z d)-center B z) ≤ 20*B := by
  have h := Choice.torusNorm_le L (center B (target z d)-center B z) 0
  rw [period_zero,add_zero] at h
  refine h.trans ?_
  rcases d with _|d
  · simp only [target,sub_self,norm_zero]
    positivity
  have he : ‖center B (target z (some d))-center B z‖^2 = (10*B)^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    cases d <;>
      simp [target,Block.step,atLine,center,coord,Real.norm_eq_abs,sq_abs] <;> ring
  nlinarith [sq_nonneg B]

lemma sites (hb : 0 < B) (hl : 0 < L) (hs : 10*B*((g:ℝ)^f) ≤ L) (ht : 45*B ≤ t) :
    Sites L B t (region g f) (center B) := by
  refine ⟨?_,fun z _ => move hb L z,ht⟩
  intro z hz w hw p hx hy
  by_contra he
  have hh := far hb hl hs hz hw he
  unfold Near at hx hy
  rw [Choice.torusNorm_sub_comm] at hx
  linarith only [hh,hb,hx,hy,triangle L (center B z) p (center B w)]

end Bulk.Avenue
