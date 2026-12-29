module

public import Bulk.BayDouble

/-! # Choosing the number of boxes at the mean spacing scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}
variable {R : ℝ} {I : Finset (Fin j)} {G H : Tests j} {U : Fin j → Space → ℝ}
open Half
variable {P Q : Vec Space n} {S : Finset (Fin n)}
open RareArms Chessboard

variable {d : ℝ}

lemma unit_time (ht : 0 < t) (hd : d ≤ 1) (hb : 32 ≤ d*t*√t) : 1 ≤ t := by
  by_contra! h
  have hs := Real.sqrt_le_one.mpr h.le
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd ht.le)
    (Real.sqrt_nonneg t)
  nlinarith

lemma choose_boxes (ht : 0 < t) (hd : 0 < d) (hb : 32 ≤ d*t*√t) (hs : √t ≤ L)
    (m : ℕ) (hm : d*L^3 ≤ 2*m) :
    ∃ k : ℕ, 0 < k ∧ L/k ≤ √t ∧ 2*k^3 ≤ m := by
  have ht' := Real.sqrt_pos.mpr ht
  have hL := ht'.trans_le hs
  let k := ⌈L/√t⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hl : L/√t ≤ k := Nat.le_ceil _
  have hu : (k:ℝ) ≤ 2*(L/√t) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ L/√t by positivity),
      (one_le_div ht').mpr hs]
  refine ⟨k,hk,(div_le_iff₀ (by positivity : (0:ℝ) < k)).mpr
    (by rw [mul_comm];exact (div_le_iff₀ ht').mp hl),?_⟩
  have hq : 2*(k:ℝ)^3 ≤ m := by
    have h₁ : 2*(k:ℝ)^3 ≤ 16*L^3/(t*√t) := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 3)
        (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
      rw [mul_pow,div_pow,show (√t)^3 = t*√t by rw [pow_succ,Real.sq_sqrt ht.le]]
      ring
    refine h₁.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    linarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ L^3 by positivity),
      mul_le_mul_of_nonneg_right hm (show 0 ≤ t*√t by positivity)]
  exact_mod_cast hq

lemma shorter (ht : 0 < t) (hd : 0 < d) (h : d * (t/2)*√(t/2) < 32) :
    d*t*√t ≤ 128 := by
  have hs : √t ≤ 2*√(t/2) := by
    rw [Real.sqrt_le_iff]; constructor
    · positivity
    nlinarith [Real.sq_sqrt (show 0 ≤ t/2 by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ d*t by positivity)]

end Bulk.Bay
