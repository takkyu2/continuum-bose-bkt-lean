module

public import Bulk.BrookScale
public import Bulk.BrookShift
public import Bulk.BrookSmooth

/-! # Uniform trace ratios at and beyond the diffusion scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Brook
open MeasureTheory Metric Chessboard RareArms Cove LoopBounds Filter Topology
open scoped ENNReal Nat
variable {μ : Measure Space} [SigmaFinite μ] {A : Ker μ} {x y z o : Space}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V B : ℝ≥0∞}
    {v : Space → ℝ≥0∞}

def G := max 1 (max ceiling (1/floorMass))

lemma G_one : 1 ≤ G := le_max_left _ _
lemma G_pos : 0 < G := zero_lt_one.trans_le G_one

structure Fit (p : ℕ) (s h : ℝ) : Prop where
  steps : 0 < p
  step : 0 < h
  time : 2*(p:ℝ)*h = s

variable (f : Fit p s h)
include f

lemma Fit.pos : 0 < s := by
  have := f.steps; have := f.step
  rw [← f.time];positivity

lemma Fit.high (o : Space) :
    zed (path o s h) p ≤ ENNReal.ofReal G :=
  (upper o f.step f.pos f.steps f.time.ge).trans
    (ENNReal.ofReal_le_ofReal (le_max_of_le_right (le_max_left _ _)))

lemma Fit.low (o : Space) (hn : 0 < n) (hn' : n ≤ 8*p) :
    1 ≤ ENNReal.ofReal G * zed (path o s h) n := by
  have he : 2*(n:ℝ)*h ≤ 8*s := by
    rw [← f.time]
    have := f.step
    calc
      _ ≤ 2*(((8*p:ℕ):ℝ))*h := by gcongr
      _ = _ := by push_cast; ring
  refine le_trans ?_ (mul_le_mul_right (lower o f.step f.pos hn he) _)
  rw [← ENNReal.ofReal_mul G_pos.le,ENNReal.one_le_ofReal]
  exact (div_le_iff₀ floor_pos).mp (le_max_of_le_right (le_max_right _ _))

lemma Fit.ratio (o : Space) (hn : p ≤ n) (hl : l ≤ 7*p) :
    zed (path o s h) n ≤ ENNReal.ofReal G ^ 2 * zed (path o s h) (n+l) := by
  have he := f.low o (show 0 < p+l by have := f.steps;omega) (by omega)
  have hh := shift (path_star o s h) (path_fin o s f.step) f.steps hn l
  refine le_trans (le_mul_of_one_le_left' he) ?_
  rw [mul_assoc,sq,mul_assoc]
  exact mul_le_mul_right (hh.trans (mul_le_mul_left (f.high o) _)) _

lemma Fit.floor (o : Space) (hn : 0 < n) :
    1 ≤ (ENNReal.ofReal G ^ 2)^n * zed (path o s h) (n*p) := by
  have hp := f.steps
  induction n,hn using Nat.le_induction with
  | base =>
    rw [show Nat.succ 0 = 1 from rfl,one_mul,pow_one,sq]
    exact (f.low o hp (by omega)).trans (mul_le_mul_left
      (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr G_one)) _)
  | succ n hn ih =>
    rw [add_mul,one_mul,pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_right (f.ratio o (Nat.le_mul_of_pos_left _ hn) (by omega)) _)

end Bulk.Brook
