module

public import Bulk.MarshRate

/-! # Choosing all three contributions below the prescribed tolerance -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Marsh
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}

lemma bill_bound {I F : ℝ} (hd : 0 < d) (hR : 0 < R) (hC : 0 < C)
    (hF : 0 < F) (hη : 0 < η) (hM : 0 ≤ M) (he : rate I C F η ≤ ε)
    (hx : (fac x)^(k+1) ≤ fac (12*I))
    (ht : turns L t k 0 0 ≤ ENNReal.ofReal (2*(η^2*d)))
    (ha : 64*b^3 ≤ η^2/d)
    {J : ℝ≥0∞} (hh : J ≤ ENNReal.ofReal (F*η^2)) :
    bill L t k (fac x) 1 (ENNReal.ofReal (M*(64*(2*R)^3))) (ENNReal.ofReal (64*b^3)) J
      (ENNReal.ofReal (2*(C*(M*(d*R^3))))) (ENNReal.ofReal (1/η)) (ENNReal.ofReal η) ≤
    ENNReal.ofReal (ε*(M*(d*R^3))) := by
  unfold Pond.bill
  have ha' := ENNReal.ofReal_le_ofReal ha
  refine le_trans (mul_le_mul' hx (add_le_add (add_le_add (mul_le_mul_right
    (mul_le_mul_left ht 1) _) (mul_le_mul' ht (mul_le_mul_right (mul_le_mul_left ha' _) _)))
    (mul_le_mul_left (add_le_add (mul_le_mul_right hh _) le_rfl) _))) ?_
  rw [mul_one,show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,fac]
  simp (disch := positivity) only [← ENNReal.ofReal_mul,← ENNReal.ofReal_add]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ M*(d*R^3)))
  unfold rate
  field_simp
  ring

lemma cost (L : ℝ) (hi : 0 < strength v) (hd : 0 < d) (hT : d ≤ T) (hA : 0 < A)
    (hC : 0 < C) (hD : 0 < D) (hb : 0 < b) (hη : 0 < η)
    (he : rate (strength v) C (charge A D) η ≤ ε)
    (hk : k*(d*(1/T)) ≤ 2)
    (ht : turns L (1/T) k 0 0 ≤ ENNReal.ofReal (2*(η^2*d)))
    (ha : 64*b^3 ≤ η^2/d)
    (hp : pheat L (k*(1/T)) 0 ≤ ENNReal.ofReal (2*(critical*(√d)^3))) (m : ℕ) :
    let R := A/√d
    bill L (1/T) k (fac (3*(d*strength v/T)+d*strength v/T)) 1
      (ENNReal.ofReal (m*(64*(2*R)^3))) (ENNReal.ofReal (64*b^3))
      (Cane.fee L (k*(1/T)) b (ENNReal.ofReal (D*(d*R^3))))
      (ENNReal.ofReal (2*(C*(m*(d*R^3))))) (ENNReal.ofReal (1/η)) (ENNReal.ofReal η) ≤
      ENNReal.ofReal (ε*(m*(d*R^3))) := by
  have hc := critical_pos
  have hs := Cane.scale_pos
  have hf : 0 < charge A D := by unfold charge;positivity
  exact bill_bound hd (by positivity) hC hf hη (by positivity) he
    (growth hi hd hT hk) ht ha (paid hd hA hD hb ha hp)

end Bulk.Marsh
