module

public import Bulk.BrookEscape

/-! # Bounding the first excursion through the endpoint kernel -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Brook
open MeasureTheory Metric Chessboard RareArms Cove LoopBounds Filter Topology
open scoped ENNReal Nat
variable {μ : Measure Space} [SigmaFinite μ] {A : Ker μ} {x y z o : Space}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V B : ℝ≥0∞}
    {v : Space → ℝ≥0∞}

lemma restricted_step (hh : 0 < h) (ht : 0 < t) (x y : Space)
    (F : Space → ℝ≥0∞) (hF : Measurable F)
    (he : ∀ z, walk t z y ≤ (ball o (radius s)).indicator F z + U) :
    walk (h+t) x y ≤ (∫⁻ z, walk h x z * F z ∂room s o) + U := by
  have hm := hF.indicator (show MeasurableSet (ball o (radius s)) from measurableSet_ball)
  rw [← walk_join hh ht]
  refine (lintegral_mono (μ:=volume) fun z => mul_le_mul_right (he z) (walk _ x z)).trans_eq ?_
  simp_rw [mul_add]
  have hw : Measurable (walk h x) := walk_meas measurable_const measurable_id
  have hmf : Measurable fun z => walk h x z * (ball o (radius s)).indicator F z := hw.mul hm
  rw [lintegral_add_left hmf,lintegral_mul_const _ hw,walk_int hh,one_mul]
  rw [room,← lintegral_indicator measurableSet_ball]
  congr 1
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ ball o (radius s) <;> simp [hz]

lemma rebate (hh : 0 < h) (hs : 0 < s) (hn : 0 < n) (ht : (n:ℝ)*h ≤ 8*s)
    (hy : y ∈ ball o (√s)) (x : Space) :
    walk (n*h) x y ≤ (run (path o s h) n).1 x y + ENNReal.ofReal (heat (8*s) 0/2) := by
  induction n,hn using Nat.le_induction generalizing x with
  | base => simp [run,pw,path]
  | succ n hn ih =>
    have ht' : (n:ℝ)*h ≤ 8*s := by push_cast at ht;linarith
    rw [add_comm n,run_add _ (by omega) hn,Chessboard.mul_apply,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    refine restricted_step hh (by positivity) x y _ ((run (path o s h) n).measurable_comp
      measurable_id measurable_const) ?_
    intro z
    by_cases hz : z ∈ ball o (radius s)
    · rw [Set.indicator_of_mem hz];exact ih ht' z
    refine le_add_left (ENNReal.ofReal_le_ofReal (escape (by positivity) ht' ?_))
    rw [mem_ball] at hz hy
    have he := dist_triangle z y o
    rw [dist_comm z y,dist_eq_norm y z] at he
    have hr : √(8*s) ≤ 3*√s := by
      rw [Real.sqrt_mul (by norm_num)]
      gcongr;rw [Real.sqrt_le_iff];norm_num
    unfold radius at hz
    linarith [Real.sqrt_nonneg s]

lemma core (hh : 0 < h) (hs : 0 < s) (hn : 0 < n) (ht : (n:ℝ)*h ≤ 8*s)
    (hy : y ∈ ball o (√s)) :
    ENNReal.ofReal (heat (8*s) 0/2) ≤ (run (path o s h) n).1 y y := by
  let b := ENNReal.ofReal (heat (8*s) 0/2)
  have hh' : 0 < (n:ℝ)*h := by positivity
  have hg : b+b ≤ walk (n*h) y y := by
    have hp := peak_pos (show 0 < 8*s by positivity)
    unfold b
    rw [walk,sub_self,← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]
    exact ENNReal.ofReal_le_ofReal (peak_drop hh' ht)
  exact (ENNReal.add_le_add_iff_left (show b ≠ ∞ from ENNReal.ofReal_ne_top)).mp
    ((hg.trans (rebate hh hs hn ht hy y)).trans_eq (add_comm _ _))

end Bulk.Brook
