module

public import Bulk.TideTail

/-! # Size of the loss terms in units of the particle number per ball -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tide
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin Marsh Shoal Fen
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}
    {f : Space → ℝ} {π : Perm (Fin n)} {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

def target (m : ℕ) (u d : ℝ) := (m:ℝ)*u/√d

lemma threshold (hd : 0 < d)
    (he : 2048*A^3*ε ≤ u) (m : ℕ) :
    1024 * (ε*(m*(d*(A/√d)^3))) ≤ target m u d / 2 := by
  rw [cubed hd]
  unfold target
  have hm := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) m)
  field_simp
  linarith

lemma below (hL : 0 < L) (hd : 0 < d) (hA : 0 < A) (hε : 0 < ε)
    (he : 2048*A^3*ε ≤ u) (hcrit : critical*(√T)^3 ≤ ε*d)
    (O : Fin m → Space) :
    Shore.vol L (zone L (A/√d) O)*(critical*(√T)^3+ε*d) ≤ target m u d/2 := by
  have hp := critical_pos
  refine le_trans (mul_le_mul (volume hL (show 0 < A/√d by positivity) O)
    (add_le_add hcrit le_rfl) (by positivity) (by positivity)) ?_
  refine le_trans ?_ (threshold hd he m)
  exact le_of_eq (by ring)

lemma lower (hh : Dune.Result v L T d δ (4*u) B n) (hd : 0 < d)
    (hB : B ≤ A) (h : Separated L (A/√d) O) (hA : 0 < A)
    (hO : ∀ j, Metric.ball (O j) (A/√d) ⊆ cell L) :
    laplace v L T (-(δ*(d*(1/T)))) (zone L (A/√d) O) n ≤
      fac (-(δ*(d*(1/T))*(4*target m u d))) * Surf.Z v L T n := by
  have hb := div_le_div_of_nonneg_right hB (Real.sqrt_nonneg d)
  have hr : 0 < A/√d := by positivity
  rw [fac_shift,neg_neg,show 4*target m u d = m*(4*u*(1/√d)) by unfold target;ring]
  refine hh m O _ (fun j => Set.Subset.trans (Metric.ball_subset_ball hb) (hO j)) ?_ (zone_le h hr)
  intro p
  refine sum_le_sum fun j _ => ENNReal.toReal_mono ?_ (disk_mono (hb.trans (by linarith :
    A/√d ≤ 2*(A/√d))) L _ _)
  unfold disk;split <;>simp

end Bulk.Tide
