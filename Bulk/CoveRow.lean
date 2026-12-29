module

public import Bulk.CoveTrace

/-! # The distinguished label in the physical one-body density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

open Half Surf

def first (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (x : Space) :
    TraceFn Space n :=
  fun X z Y => (Half.heat hv hL ht (n+1)).1 (put x X) (put z Y)

lemma first_nice (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (x : Space) :
    nice (first hv hL ht n x) :=
  (Half.heat hv hL ht (n+1)).measurable_comp (by fun_prop) (by fun_prop)

lemma first_stable (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (x : Space) :
    stable (first hv hL ht n x) := by
  intro e X z Y
  unfold first
  rw [← extend_put,← extend_put,heat_perm hv hL ht (n+1) (extend e)]

def Dens (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (x y : Space) :=
  Z v L T (n+1) * ENNReal.ofReal (row v L T n x y)

lemma first_val (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x y : Space) :
    total (box L) (first hv hL (one_div_pos.mpr hT) n x) y = Dens v L T n x y := by
  have he (X : Vec Space n) :
      terms (first hv hL (one_div_pos.mpr hT) n x) y X =
      symHeat v L (1/T) (put x X) (put y X) := by
    rw [← heat_bose hv hL (one_div_pos.mpr hT)]
    unfold terms first
    refine sum_congr rfl fun π _ => congrArg ((Half.heat hv hL (one_div_pos.mpr hT) (n+1)).1 (put x X)) ?_
    funext i; cases i using Fin.cases <;> simp [drop]
  rw [total]
  simp_rw [he]
  have hf : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hg := open_eq hv hL hT n x y
  rw [reduced,cellVol,Unfold.restrict_cell_pi] at hg
  unfold put Half.box
  rw [hg,← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel hf (ENNReal.natCast_ne_top _),one_mul]
  rfl

end Bulk.Cove
