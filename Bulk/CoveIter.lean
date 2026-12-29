module

public import Bulk.CoveStripe
public import Bulk.CoveContract

/-! # Iteration up to an arbitrary even prefix of the open path -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

open Surf

def remnant (v : Space → ℝ≥0∞) (L T a : ℝ) (n j : ℕ) :=
  ENNReal.ofReal (Real.exp (-a*√T*j)) * (Z v L T (n+1) * ENNReal.ofReal ((n+1:ℝ)/L^3))

lemma remnant_succ (v : Space → ℝ≥0∞) (L T a : ℝ) (n j : ℕ) :
    remnant v L T a n (j+1) = ENNReal.ofReal (Real.exp (-a*√T)) * remnant v L T a n j := by
  rw [remnant,remnant,Nat.cast_add_one,show -a * √T * (j+1:ℝ) =
    -a * √T + -a * √T * j by ring,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le,mul_assoc]

theorem peel (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (ht : T ≤ 1)
    (hl : Loss v a) (n j : ℕ) (p q : Space) :
    Dens v L T (n+2*j) p q ≤ strip v L T n (2*j) p q + remnant v L T a n j := by
  induction j generalizing p with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,strip,range_zero,sum_empty,zero_add,remnant,
      Nat.cast_zero,mul_zero,Real.exp_zero,ENNReal.ofReal_one,one_mul,Dens]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (density_bounds hv hL hT n p q).2.2) _
  | succ j ih =>
    have hh := one_div_pos.mpr hT
    rw [Nat.mul_succ,← Nat.add_assoc,strip_step,remnant_succ,add_assoc (hop _ _ _ _ * _ + _)]
    refine (two hv hL hT _ _ _).trans (add_le_add le_rfl ((send_mono hv hL hh p ih).trans ?_))
    have hm : Measurable fun u => strip v L T n (2*j) u q := by unfold strip; fun_prop
    rw [send_add hv hL hh p hm]
    refine add_le_add (strip_send hv hL hT _ _ _ _) ?_
    have he := send_mul hv hL hh p (f:=fun _ => 1) measurable_const (remnant v L T a n j)
    simp only [one_mul] at he
    exact he.le.trans (mul_le_mul_left (hl hv hL hT ht p) _)

end Bulk.Cove
