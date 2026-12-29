module

public import Bulk.CabinKernel

/-! # Finite-range separation for the independently tilted strings -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cabin
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)
open BoseGas2D.Gas (pairSum)
open Basin (fac fac_fin)
variable {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
open Haven
variable [Fintype ι] [DecidableEq ι] {X Y : ι → Space} {G : SimpleGraph ι} {q : ℝ}


lemma clear (g : Guard v C R) (hr : R ≤ r) {x' y' : Space}
    {P Q : Paths n j} (hp : Inside L r x P) (hq : Inside L r x' Q)
    (hy : torusNorm L (y-x) ≤ r) (hy' : torusNorm L (y'-x') ≤ r)
    (hs : 5*r < torusNorm L (y'-y)) (l : ℕ) (h : ℝ) :
    cross v L h l P Q = 0 := by
  have hf (i w u) : pairValue v L (P i u-Q w u) = 0 := by
    have h₁ := triangle L y' x' y
    have h₂ := triangle L x' (Q w u) y
    have h₃ := triangle L (Q w u) (P i u) y
    have h₄ := triangle L (P i u) x y
    rw [Choice.torusNorm_sub_comm L x' (Q w u)] at h₂
    rw [Choice.torusNorm_sub_comm L (Q w u) (P i u)] at h₃
    rw [Choice.torusNorm_sub_comm L x y] at h₄
    exact g.far _ _ (by linarith only [hp i u,hq w u,hy,hy',hs,h₁,h₂,h₃,h₄,hr])
  simp [Inward.cross,legEnergy,hf]

lemma Fit.close (f : Fit ha v C R L h r s A H) (e : Link L h r s H (k+1) E x y) :
    torusNorm L (y-x) ≤ r := by
  have he := e.near
  rw [← total ha] at he
  exact he.trans f.ratio

def kernels (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (L h r : ℝ) (l : ℕ)
    (E : Paths m j) (X Y : ι → Space) := fun i => kernel ha v L h r l E (X i) (Y i)

lemma Fit.apart (f : Fit ha v C R L h r s A H)
    (e : ∀ i, Link L h r s H (k+1) E (X i) (Y i))
    (hg : ∀ i w, i ≠ w → ¬ G.Adj i w → 5*r < torusNorm L (Y w-Y i)) (l : ℕ) :
    (system f.meas L f.step l (k+1) j).Apart (kernels ha v L h r l E X Y) G := by
  letI : ∀ i, IsProbabilityMeasure (kernels ha v L h r l E X Y i) := fun i => f.probability (e i) l
  have hp : ∀ᵐ P ∂Measure.pi (kernels ha v L h r l E X Y), ∀ i, Inside L r (X i) (P i) := by
    refine ae_all_iff.2 fun i => ?_
    exact (Measure.tendsto_eval_ae_ae (μ:=kernels ha v L h r l E X Y) (i:=i)).eventually
      (kernel_inside ha f.meas L h r l E (X i) (Y i))
  filter_upwards [hp] with P hP
  intro i w hi hw
  exact clear f.guard f.reach (hP i) (hP w) (f.close (e i)) (f.close (e w)) (hg i w hi hw) l h

end Bulk.Cabin
