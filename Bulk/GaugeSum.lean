module

public import Bulk.DialMatch
public import Bulk.SideAll

/-! # Summing local phase differences along one leg -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gauge
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
open Estuary Yard Basin
open Cove (Vec)
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim)
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_pi_pi)
variable {X Y : Fin n → Space} {Z : Paths (spare σ k G).card j}
    {T₀ : G → Paths (k+1) j} {e : Aligned k W G σ π}
open Depot
variable {A₁ : G → Space} {O : Point → Space}
open Dial Side Bulk.Cubic
variable {P₀ : ℝ} {o : Space} {obs : Bulk.Test p}


def after (w : Leg j) (y : Space) (t : Fin (j+1)) := nextPoint w (fun _ => y) t

def segment (L : ℝ) (z : Space) (w : Leg j) (y : Space) :=
  ∑ t, cost L z (w t) (after w y t)

def phase (L : ℝ) (z : Space) (π : Perm (Fin n)) (P : Paths n j) :=
  ∑ i, segment L z (P i) (P (π i) 0)

lemma measurable_phase (L : ℝ) (z : Space) (π : Perm (Fin n)) :
    Measurable (phase (j:=j) L z π) := by
  unfold phase segment
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun w _ => ?_
  refine Anchor.apply₂ (measurable_cost L z) (by fun_prop) ?_
  unfold after nextPoint
  by_cases ht : w.val < j
  · simp only [dite_eq_left ht];fun_prop
  simp only [dite_eq_right ht];fun_prop

lemma telescope (w : Leg j) (y : Space) (F : Space → ℝ) :
    (∑ t, (F (after w y t) - F (w t))) = F y - F (w 0) := by
  rw [sum_sub_distrib,Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun t => F (w t))]
  have he : ∀ i : Fin j, after w y i.castSucc = w i.succ :=
    fun i => dif_pos i.isLt
  simp only [he,show after w y (Fin.last j) = y from dif_neg (lt_irrefl j)]
  ring

lemma near (hl : 0 < L) (hr : 4*r < L) (z : Space) (w : Leg j) (y : Space)
    (hx : ∀ i, torusNorm L (w i-o) ≤ r) (hy : torusNorm L (y-o) ≤ r) :
    segment L z w y = cost L z o y - cost L z o (w 0) := by
  refine Eq.trans ?_ (telescope w y (cost L z o))
  refine sum_congr rfl fun t _ => Dial.step hl z (hx t) ?_ hr
  unfold after nextPoint
  split
  · exact hx _
  exact hy

end Bulk.Gauge
