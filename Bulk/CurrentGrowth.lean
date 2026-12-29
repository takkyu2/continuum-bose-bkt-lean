module

public import Bulk.CurrentScale

/-! # Uniform bounds on the growth of the tilted weight along one chain -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Current
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}
open Lagoon
variable {π : Perm (Fin n)} {u w M H : ℝ≥0∞} {g : Fin n → ℝ≥0∞}

lemma growth (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hc : 0 < c)
    (hx' : h ≤ 1) (h₁ : 1 ≤ k*h) (h₂ : k*h ≤ 2)
    (h₃ : 16*Real.exp (3*c) ≤ a*b) :
    k*(a*(b*h)) ≤ 2*b ∧ 16*Real.exp (c*h)^(k+1) ≤ k*(a*(b*h)) ∧
    16*(Real.exp (c*h)^(k+1)*(1/(16*Real.exp (3*c)))) ≤ 1 := by
  have hu : Real.exp (c*h)^(k+1) ≤ Real.exp (3*c) := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right (add_le_add h₂ hx') hc.le]
  rw [show k*(a*(b*h)) = a*b*(k*h) by ring]
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ 1*b*2 := by gcongr
      _ = _ := by ring
  · exact (mul_le_mul_of_nonneg_left hu (by norm_num)).trans
      (h₃.trans (le_mul_of_one_le_right (by positivity) h₁))
  rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

lemma volume_bound {R : ℝ} (hs : 0 < s) (hd : 0 < d) (hb : 0 < b)
    (hr : 128*(b+1) ≤ R) (hw : turns L t k 0 0 ≤ ENNReal.ofReal (2*d)) :
    ENNReal.ofReal (64*s^3)*((ENNReal.ofReal b+1)*turns L t k 0 0) ≤
      ENNReal.ofReal (R*d*s^3) := by
  refine (mul_le_mul_right (mul_le_mul_right hw _) _).trans ?_
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add hb.le zero_le_one,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hr hd.le) (pow_nonneg hs.le 3))

end Bulk.Current
