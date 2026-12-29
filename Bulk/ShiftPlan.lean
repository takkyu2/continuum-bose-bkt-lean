module

public import Bulk.ShiftFare

/-! # All grid sizes selected by the cut use the same test function -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open Finset Classical
variable {R k m : ℕ} {s F a G L U r : ℝ} {w : Fin 3 → ℤ}

lemma schedule (ha : 0 < a) (hG : 0 < G) (hL : 0 < L) (hl : (4*(2+G)/a)^2 ≤ L)
    (hr : r ≤ a*L/4) (hw : inside (Real.sqrt L + r) w)
    (hm : 4 ≤ m) (hm' : a*L ≤ m) (hmL : (m:ℝ) ≤ L) :
    Plan w (G * Real.sqrt L) (fare a G L r) m := by
  have h : 4*(2+G)/a ≤ Real.sqrt L :=
    (Real.le_sqrt (by positivity) hL.le).mpr hl
  rw [div_le_iff₀ ha] at h
  have hh := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg L)
  rw [mul_right_comm (Real.sqrt L),← sq,Real.sq_sqrt hL.le] at hh
  refine ⟨hm,by positivity,by unfold fare;positivity, (2+G)*Real.sqrt L + r,_,hw,?_,?_,
    sufficient hL ha hm' hmL⟩
  · linarith only [Real.sqrt_le_sqrt hmL]
  · linarith only [hh,hr,hm']

lemma point_of_fare {P : ℝ} (ha : 0 < a) (hL : 0 < L)
    (h : share/4 ≤ fare a G L r * P) :
    (share/108 * Real.exp (-(12*(2+G)^2/a))) *
      Real.exp (-(12/a*r^2/L)) / (Real.sqrt L)^3 ≤ P := by
  unfold fare at h
  rw [show 12*((2+G)^2+r^2/L)/a = 12*(2+G)^2/a + 12/a*r^2/L by ring,Real.exp_add] at h
  rw [Real.exp_neg,Real.exp_neg]
  field_simp at h ⊢
  linarith

end Bulk.RelayShift
