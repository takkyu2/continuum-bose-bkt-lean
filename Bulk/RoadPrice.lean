module

public import Bulk.RoadReal

/-! # All marking costs fit into an exponential per site -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Road
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Filter Topology Current Shoal Inward Cabin
open Bay (Paths)
open Cove Porch Sail Basin Quay
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T} {O : Fin m → Space} {Y : Paths n j}
    {S : Finset ι} {X : ι → Space}
variable {π : Perm (Fin n)} {i w' : Fin n} {N : ℝ}
open Gate Wire
variable {F : Fin n → Space} {I W : Finset (Fin n)} {P : Finset (Fin m)} {o : Space}


lemma overhead {P y : ℝ} (hy : 4+P ≤ y) (hm : 0 < m) :
    (3+(2:ℝ)^m)*Real.exp (-(m*y)) ≤ Real.exp (-(m*P)) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  have hp : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  have hx : 2^m ≤ Real.exp m := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) m |>.trans_eq (Real.exp_nat_mul 1 m).symm
  calc
    _ ≤ Real.exp 3 * Real.exp m * Real.exp (-(m*y)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      refine le_trans (b:=4*2^m) (by linarith) ?_
      exact mul_le_mul (by linarith [Real.add_one_le_exp 3]) hx (by positivity) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ (m:ℝ) by positivity)]

lemma choose {X y : ℝ} (hX : 0 < X) (hy : 0 < y)
    (hu : 0 < u) (ha : 0 < A) (hδ : 0 < δ) (hM : M ≤ y) :
    ∃ J D d₀ c : ℝ, 0 < J ∧ 1 ≤ D ∧ 0 < d₀ ∧
    ∀ {d b : ℝ}, 0 < d → d ≤ d₀ → 0 < b → d*b^3 = δ → ∀ m : ℕ,
      Prices (A/√d) b D M (J*√d) (X/2*(m/√d)) (u*(m/√d)) (m*y) (m*c) m := by
  let J := 24*y/(X/2)
  let c := Real.exp 1*(u*J)+y
  let D := c*cap A δ/(X/2)
  let F := Real.exp 1*(u*J^2)
  have hj : 0 < J := by unfold J;positivity
  have hc : 0 < c := by unfold c;positivity
  have hF : 0 < F := by unfold F;positivity
  have hp : 0 < X/2 := by positivity
  refine ⟨J,max 1 D,(y/F)^2,c,hj,le_max_left ..,by positivity,?_⟩
  intro d b hd hd' hb he m
  refine prices hd hb he (zero_lt_one.trans_le (le_max_left ..)) hM
    ((div_le_iff₀' hp).mp le_rfl) ((div_le_iff₀ hp).mp (le_max_right ..)) le_rfl ?_ m
  exact (le_div_iff₀' hF).mp (Real.sqrt_le_iff.mpr ⟨by positivity,hd'⟩)

end Bulk.Road
