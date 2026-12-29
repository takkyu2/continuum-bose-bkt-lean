module

public import Gas.GaugeOpen
public import Gas.GaugeTrace

/-! # Paying for each endpoint by a local second moment and a reflected thermal trace -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Gauge
open RareArms Chessboard

variable {v : ℝ → ℝ≥0∞} {L T : ℝ} {k n m p : ℕ}

def countSq (L : ℝ) (c : Fin 2 → ZMod k) (X : Fin n → Plane) :=
  ENNReal.ofReal ((boxCount L k {c} X : ℝ)^2)

lemma countSq_eq (L : ℝ) (c : Fin 2 → ZMod k) (X : Fin n → Plane) :
    countSq L c X = (boxCount L k {c} X : ℝ≥0∞)^2 := by
  simp [countSq,ENNReal.ofReal_pow]

theorem side (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    (c : Fin 2 → ZMod k) {D U q : ℝ≥0∞} (hq : q ≠ ⊤) (M B : ConfKer (boxM L) n)
    (hr : ∀ X w, w ≠ ⊤ → q*w*line M X ≤
      2*w^2 * avg (dyadicPow (p+1) (step hv L (1/T/2^(p+1)) m n)) X X + q^2*line B X)
    (hm : gridMean v L T m (fun w : Legs n (2^(p+1)-1) =>
      ENNReal.ofReal ((boxCount L k {c} (fun i => w i 0) : ℝ)^2)) ≤ D)
    (hb : (∫⁻ X, line B X ∂confM (boxM L) n) ≤ U) :
    q * marked c M ≤ 2 * (D * gridPart v L T m (2^(p+1)-1) n) + q^2 * U := by
  let A := dyadicPow (p+1) (step hv L (1/T/2^(p+1)) m n)
  have hF : Measurable (fun X : Fin n → Plane => countSq L c X) := by
    simp_rw [countSq_eq,sum_spot]
    exact (Finset.measurable_fun_sum _ fun i _ =>
      (measurable_spot L c).comp (measurable_pi_apply i)).pow_const _
  have ha : Measurable (fun X => 2 * (countSq L c X * avg A X X)) :=
    (hF.mul (measurable_avg A measurable_id measurable_id)).const_mul _
  rw [marked,← lintegral_const_mul' _ _ hq]
  calc _ ≤ ∫⁻ X, 2 * (countSq L c X * avg A X X) + q^2*line B X ∂confM (boxM L) n := by
          refine lintegral_mono fun X => ?_
          rw [countSq_eq,← mul_assoc,← mul_assoc]
          exact hr X _ (ENNReal.natCast_ne_top _)
    _ ≤ _ := by
      rw [lintegral_add_left ha, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        lintegral_const_mul' _ _ (by finiteness : q^2 ≠ ⊤)]
      unfold A
      rw [slice_power hv hL hT _ _ hF (fun _ => ENNReal.ofReal_ne_top)]
      exact add_le_add (mul_le_mul_right (mul_le_mul_left hm _) _) (mul_le_mul_right hb _)

theorem back (B : ConfKer (boxM L) n) :
    (∫⁻ X, line (star B) X ∂confM (boxM L) n) = ∫⁻ X, line B X ∂confM (boxM L) n := by
  rw [trace_line,star_star,symTr_comm,trace_line]

theorem double_related {f g : Plane → ℝ} (hv : Measurable v) (L h : ℝ) (m n : ℕ)
    (hf : Measurable f) (he : ∀ x, f x = 2*g x) (p : ℕ) :
    Related (fun X => 2 * total g X) (dyadicPow p (bent hv L h m n hf))
      (dyadicPow p (step hv L h m n)) := by
  have hfg : (total f : (Fin n → Plane) → ℝ) = fun X => 2 * total g X := by
    ext X
    simp only [total,he,Finset.mul_sum]
  rw [← hfg]
  exact (related_bent hv L h m n hf).pow p

end BoseGas2D.Gas.Gauge
