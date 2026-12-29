module

public import Bulk.DialLift

/-! # Normalized phase and additivity for short lifts -/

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


def read (L : ℝ) (z x : Space) : ℝ := (z 0*x 0 + z 1*x 1 + z 2*x 2)/L

lemma read_add (L : ℝ) (z x y : Space) :
    read L z (x+y) = read L z x + read L z y := by
  simp only [read,PiLp.add_apply];ring

lemma read_sub (L : ℝ) (z x y : Space) :
    read L z (x-y) = read L z x - read L z y := by
  simp only [read,PiLp.sub_apply];ring

def cost (L : ℝ) (z x y : Space) := read L z (lift L (y-x))

@[fun_prop] lemma measurable_cost (L : ℝ) (z : Space) :
    Measurable (Function.uncurry (cost L z)) := by
  change Measurable (fun p : Space × Space => read L z (lift L (p.2-p.1)))
  exact (show Measurable (read L z) from by unfold read;fun_prop).comp
    ((measurable_lift L).comp (measurable_snd.sub measurable_fst))

lemma step (hl : 0 < L) (z : Space) (hx : torusNorm L (x-o) ≤ r)
    (hy : torusNorm L (y-o) ≤ r) (hr : 4*r < L) :
    cost L z x y = cost L z o y - cost L z o x := by
  have hh : ‖lift L (y-o) - lift L (x-o)‖ < L/2 := by
    refine (norm_sub_le ..).trans_lt ?_
    rw [norm_lift hl (by linarith),norm_lift hl (by linarith)]
    linarith
  have he : lift L (y-o) - lift L (x-o) =
      y-x + period L (-wrap L (y-o) - -wrap L (x-o)) := by
    rw [form,form,period_sub];abel
  rw [he] at hh
  unfold cost
  rw [direct hl _ _ hh,← he,read_sub]

end Bulk.Dial
