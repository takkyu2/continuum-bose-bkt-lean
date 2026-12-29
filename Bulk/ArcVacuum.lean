module

public import Bulk.Critical
public import Bulk.FugacityHeat

/-! # Two directions on the inserted cycle cost a summable amount per particle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Arc
open MeasureTheory Set Filter Topology Fugacity
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {k j m n i B : ℕ} {L T h I D x y ε η q z : ℝ}

lemma vac_nn (k : ℕ) : 0 ≤ vacuum k := by unfold vacuum;positivity

lemma long (hk : 1 ≤ k) (hj : k ≤ 2*j) : vacuum j ≤ 2^(3/2:ℝ)*vacuum k := by
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr (by omega)
  have hkj : (k:ℝ) ≤ 2*j := by exact_mod_cast hj
  have he : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hn : 4*Real.pi*k ≤ 2*(4*Real.pi*j) := by
    linarith only [mul_le_mul_of_nonneg_left hkj Real.pi_pos.le]
  unfold vacuum
  rw [Real.rpow_neg (by positivity),Real.rpow_neg (by positivity),← one_div,← one_div,mul_one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) hn (by norm_num)

def factor : ℝ := 4 * 2^(3/2:ℝ)

lemma factor_pos : 0 < factor := by unfold factor;positivity

lemma product {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (h : i+j = k) :
    (2*vacuum i)*(2*vacuum j) ≤ vacuum k * (factor*(vacuum i + vacuum j)) := by
  have hk : 1 ≤ k := by omega
  have hf := factor_pos
  unfold factor at hf
  have ha := vacuum_pos hi
  have hb := vacuum_pos hj
  have hc := vacuum_pos hk
  unfold factor
  rcases le_total i j with he|he
  · linarith only [mul_le_mul_of_nonneg_left (long hk (j:=j) (by omega)) ha.le,
      mul_nonneg (mul_nonneg hf.le hb.le) hc.le]
  · linarith only [mul_le_mul_of_nonneg_left (long hk (j:=i) (by omega)) hb.le,
      mul_nonneg (mul_nonneg hf.le ha.le) hc.le]

def Near (L : ℝ) (B : ℕ) := ∀ j, 1 ≤ j → j ≤ B → torus L j ≤ 2*vacuum j

lemma eventually_near (B : ℕ) : ∀ᶠ L : ℝ in atTop, Near L B := by
  have ht : ∀ᶠ L : ℝ in atTop, ∀ j : Fin (B+1), 1 ≤ j.val → torus L j.val ≤ 2*vacuum j.val := by
    refine Filter.eventually_all.mpr fun j => ?_
    by_cases hj : 1 ≤ j.val
    · exact ((torus_lim hj).eventually_le_const (by linarith [vacuum_pos hj])).mono
        fun _ hl _ => hl
    · exact Filter.Eventually.of_forall fun _ he => (hj he).elim
  exact ht.mono fun L hl j hj hj' => hl ⟨j,by omega⟩ hj

end Bulk.Arc
