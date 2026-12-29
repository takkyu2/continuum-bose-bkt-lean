module

public import Mathlib

/-! # Volume-independent gap parameters for the shifted density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fugacity

open Filter Topology Finset
variable {V q z C D : ℝ}

lemma window (hD : 0 < D) (hC : 0 < C) (hq : 0 < q) (h1 : q < 1) (h : z < q) :
    ∃ r a c : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < a ∧ 0 < c ∧
      2*r*C ≤ q-z ∧ a*D + Real.log q * r ≤ -c := by
  let r := min 1 ((q-z)/(2*C))
  have hr : 0 < r := by unfold r; have := sub_pos.mpr h; positivity
  have hn := Real.log_neg hq h1
  let c := -Real.log q*r/2
  have hc : 0 < c := div_pos (mul_pos (neg_pos.mpr hn) hr) two_pos
  refine ⟨r,c/D,c,hr,min_le_left _ _,by positivity,hc,?_,?_⟩
  · have ht := (le_div_iff₀ (by positivity : 0 < 2*C)).mp
      (show r ≤ (q-z)/(2*C) from min_le_right _ _)
    linarith
  · rw [div_mul_cancel₀ _ hD.ne']
    unfold c
    linarith

lemma shift_length (hV : 0 < V) (hC : 0 < C) {r : ℝ} (hr : r ≤ 1) (hv : 1 ≤ r*V)
    (hb : 2*r*C ≤ q-z) :
    ∃ k : ℕ, r*V ≤ k ∧ (k:ℝ) ≤ 2*V ∧ k*(C/V) ≤ q-z := by
  let k := ⌊r*V⌋₊+1
  have ha : r*V ≤ (k:ℝ) := by
    unfold k
    rw [Nat.cast_add_one]
    exact (Nat.lt_floor_add_one _).le
  have hu : (k:ℝ) ≤ 2*r*V := by
    unfold k
    rw [Nat.cast_add_one]
    linarith [Nat.floor_le (by linarith : 0 ≤ r*V)]
  refine ⟨k,ha,hu.trans ?_, le_trans (mul_le_mul_of_nonneg_right hu (by positivity)) ?_⟩
  · nlinarith
  · field_simp
    exact hb

end Bulk.Fugacity
