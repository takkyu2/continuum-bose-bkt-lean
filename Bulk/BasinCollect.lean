module

public import Bulk.BasinLoad
public import Bulk.BasinRemove

/-! # Integrating the lower bound simultaneously in finitely many observation balls -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Basin
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet Current
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {f : Space → ℝ} {o p : Space} {L T s t h a b c d ε R x y z : ℝ}
    {n j k m i q N : ℕ} {U V K M : ℝ≥0∞} {Z Y : ℕ → ℝ≥0∞}

lemma collect (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (hW : Measurable W) (O : Fin m → Space)
    (hs : ∀ p, ∑ j, disk L s (O j) p ≤ ENNReal.ofReal (f p))
    (h : ∀ j, K ≤ loadAt hv hL ht W s n (O j)) :
    (m:ℝ≥0∞)*K ≤ mean L (fun P : Vec Space (n+1) => reading f P * weight v L t W P) := by
  let D := fun j (P : Vec Space (n+1)) => probe (disk L s (O j)) P * weight v L t W P
  have hm (j : Fin m) : Measurable (D j) := Measurable.mul
    (Finset.measurable_sum _ (fun i _ => inner_meas _ _ measurable_const (measurable_pi_apply i)))
    (weight_meas hv hL ht hW _)
  have he : (m:ℝ≥0∞)*K ≤ ∑ j, mean L (D j) := by
    rw [← show ∑ _ : Fin m, K = (m:ℝ≥0∞)*K by simp]
    exact sum_le_sum fun j _ => (h j).trans_eq (load_disk hv hL ht hW s n (O j))
  refine he.trans ?_
  unfold mean
  rw [← mul_sum,← lintegral_finsetSum _ (fun j _ => hm j)]
  refine mul_le_mul_right (lintegral_mono fun P => ?_) _
  unfold D probe
  rw [← sum_mul,sum_comm]
  exact mul_le_mul_left (sum_le_sum fun i _ => hs (P i)) _

lemma remove_many (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (ha : 0 ≤ a)
    (hx : 0 ≤ x) (hf : Measurable f) (h₀ : ∀ p, 0 ≤ f p) (O : Fin m → Space)
    (hs : ∀ p, ∑ j, disk L s (O j) p ≤ ENNReal.ofReal (f p))
    (h : ∀ j, ENNReal.ofReal x * total v L (1/T) (reduce a f) (n+1) ≤
      loadAt hv hL (one_div_pos.mpr hT) (reduce a f) s n (O j)) :
    fac (a*(m*x)) * total v L (1/T) (reduce a f) (n+1) ≤ Surf.Z v L T (n+1) := by
  refine remove hv hL hT ha (by positivity) hf h₀ ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,mul_assoc]
  exact collect hv hL (one_div_pos.mpr hT) (red_meas hf a) O hs h

end Bulk.Basin
