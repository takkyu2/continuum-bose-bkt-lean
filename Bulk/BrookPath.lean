module

public import Bulk.BrookPower
public import Bulk.SpreadSeed

/-! # A free discrete walk killed on leaving an ordinary ball -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Brook
open MeasureTheory Metric Chessboard RareArms Cove LoopBounds Filter Topology
open scoped ENNReal Nat
variable {μ : Measure Space} [SigmaFinite μ] {A : Ker μ} {x y z o : Space}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V B : ℝ≥0∞}
    {v : Space → ℝ≥0∞}

def radius (s : ℝ) := 64*√s

def room (s : ℝ) (o : Space) := volume.restrict (ball o (radius s))

instance (s : ℝ) (o : Space) : IsFiniteMeasure (room s o) :=
  ⟨by rw [room,Measure.restrict_apply_univ];exact measure_ball_lt_top⟩

def path (o : Space) (s h : ℝ) : Ker (room s o) :=
  ⟨walk h,walk_meas measurable_fst measurable_snd⟩

lemma path_star (o : Space) (s h : ℝ) : star (path o s h) = path o s h :=
  Ker.ext fun x y => by
    change walk h y x = walk h x y
    rw [walk,walk,Unfold.heat_sub_comm h x y]

lemma path_upper (o : Space) (s : ℝ) (hh : 0 < h) (hn : 0 < n) (x y : Space) :
    (run (path o s h) n).1 x y ≤ walk (n*h) x y := by
  induction n,hn using Nat.le_induction generalizing x with
  | base => simp [run,pw,path]
  | succ n hn ih =>
    rw [add_comm n,run_add _ (by omega) hn,Chessboard.mul_apply,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,← walk_join hh (by positivity)]
    refine le_trans (lintegral_mono (fun z => mul_le_mul_right (ih z) _)) ?_
    exact setLIntegral_le_lintegral _ _

lemma path_peak (o : Space) (s : ℝ) (hh : 0 < h) (hn : 0 < n) (x y : Space) :
    (run (path o s h) n).1 x y ≤ ENNReal.ofReal (heat (n*h) 0) := by
  refine (path_upper o s hh hn x y).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [heat_zero]
  exact Unfold.heat_le (by positivity) _

lemma path_fin (o : Space) (s : ℝ) (hh : 0 < h) (n : ℕ) (hn : 0 < n) :
    zed (path o s h) n ≠ ∞ := by
  have hu := lintegral_mono (μ:=room s o) fun x => path_peak o s hh (show 0 < 2*n by omega) x x
  rw [lintegral_const] at hu
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hu

end Bulk.Brook
