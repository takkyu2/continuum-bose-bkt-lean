module

public import Bulk.BrookCore

/-! # Upper and lower bounds at a single diffusion scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Brook
open MeasureTheory Metric Chessboard RareArms Cove LoopBounds Filter Topology
open scoped ENNReal Nat
variable {μ : Measure Space} [SigmaFinite μ] {A : Ker μ} {x y z o : Space}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V B : ℝ≥0∞}
    {v : Space → ℝ≥0∞}

def ceiling := heat 1 0 * (64^3 * Spread.vol 1)
def floorMass := heat 8 0/2 * Spread.vol 1

lemma floor_pos : 0 < floorMass := mul_pos (half_pos (peak_pos (by norm_num))) (Spread.vol_pos one_pos)
lemma ceiling_pos : 0 < ceiling :=
  mul_pos (peak_pos one_pos) (mul_pos (by norm_num) (Spread.vol_pos one_pos))

lemma ball_mass (o : Space) (hs : 0 < s) :
    volume (ball o s) = ENNReal.ofReal (s^3*Spread.vol 1) := by
  rw [← Spread.vol_eq hs.le,Measure.addHaar_ball_center,Spread.vol,measureReal_def,
    ENNReal.ofReal_toReal measure_ball_ne_top]

lemma upper (o : Space) (hh : 0 < h) (hs : 0 < s) (hn : 0 < n) (ht : s ≤ 2*(n:ℝ)*h) :
    zed (path o s h) n ≤ ENNReal.ofReal ceiling := by
  have hp := peak_pos hs
  have hx (y : Space) : (run (path o s h) (2*n)).1 y y ≤ ENNReal.ofReal (heat s 0) := by
    refine (path_peak o s hh (by omega) y y).trans (ENNReal.ofReal_le_ofReal (peak_drop hs ?_))
    push_cast;exact ht
  refine (lintegral_mono (μ:=room s o) hx).trans_eq ?_
  rw [room,setLIntegral_const,radius,ball_mass _ (by positivity),← ENNReal.ofReal_mul hp.le]
  conv_lhs => arg 1;lhs; rw [← one_mul s,peak_val hs one_pos]
  have := Real.sqrt_pos.mpr hs
  unfold ceiling
  congr 1;field_simp

lemma lower (o : Space) (hh : 0 < h) (hs : 0 < s) (hn : 0 < n) (ht : 2*(n:ℝ)*h ≤ 8*s) :
    ENNReal.ofReal floorMass ≤ zed (path o s h) n := by
  have hp := Real.sqrt_pos.mpr hs
  have hc : ball o (√s) ⊆ ball o (radius s) :=
    ball_subset_ball (by unfold radius;linarith)
  have he : ENNReal.ofReal floorMass =
      ∫⁻ _x in ball o (√s), ENNReal.ofReal (heat (8*s) 0/2) := by
    have hr := peak_pos (show 0 < 8*s by positivity)
    rw [setLIntegral_const,ball_mass _ hp,← ENNReal.ofReal_mul (by positivity),
      peak_val hs (by norm_num),floorMass]
    congr 1;field_simp
  rw [he,zed,trace]
  refine le_trans ?_ (lintegral_mono' (show volume.restrict (ball o (√s)) ≤ room s o
    from Measure.restrict_mono hc le_rfl) le_rfl)
  exact setLIntegral_mono' measurableSet_ball fun y hy =>
    core hh hs (by omega) (by push_cast;exact ht) hy

end Bulk.Brook
