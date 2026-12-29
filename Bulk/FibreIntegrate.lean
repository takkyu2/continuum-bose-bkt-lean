module

public import Bulk.FibreCross
public import Bulk.FibreCharge

/-! # Integrating the midpoint inequality without losing a small point probability -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


variable {V : Type} [Fintype V] [DecidableEq V] {s : V → Set Space}
  {G R : Cover (n+1)} {U : Fin (n+1) → Cover (n+1)} {c₀ : ℝ≥0∞} {F : Perm (Fin (n+1)) → ℝ}

lemma integrate (hf : Estimate F k a) (hs : Partition (box L) s)
    (hL : 0 < L) (hg : Invariant G)
    (hgs : star G = G) (hus : ∀ i, star (U i) = U i)
    (hgp : Periodic L G) (hup : ∀ i, Periodic L (U i))
    (he : Envelope s G U c₀) (w : Wind) (q : ℕ) :
    k * moment F (slice L (dyadicPow (q+2) G) w) +
      3 * ((n+1:ℕ):ℝ≥0∞) * mass L w (dyadicPow (q+2) G) ≤
      (ENNReal.ofReal a + Fintype.card V) * mass L w (dyadicPow (q+2) G) +
      3 * ∑ i, c₀^2 * mass L w (U i * U i * rest q G) := by
  let μ := ((n+1)! : ℝ≥0∞)⁻¹ • confM (box L) (n+1)
  have hp (A : BoxKer L (n+1)) : (∫⁻ X, plain A X ∂μ) = tr A := by
    unfold μ
    rw [lintegral_smul_measure,smul_eq_mul,plain_tr]
  have hm (A : BoxKer L (n+1)) : (∫⁻ X, marked F A X ∂μ) = moment F A := by
    unfold μ
    rw [lintegral_smul_measure,smul_eq_mul,marked_tr]
  have h := lintegral_mono (μ:=μ) (crossing hf hs hL hg (hg.rest q) hgs hus hgp
    (per_rest hL hgp q) hup he w)
  rw [lintegral_add_left ((marked_meas F _).const_mul _),
      lintegral_add_left ((plain_meas _).const_mul _),
      lintegral_const_mul _ (marked_meas F _),lintegral_const_mul _ (plain_meas _),
      lintegral_const_mul _ (plain_meas _),lintegral_const_mul _ (Finset.measurable_fun_sum _
        fun i _ => (plain_meas _).const_mul _),lintegral_finsetSum _ fun i _ =>
          (plain_meas _).const_mul _] at h
  simpa only [lintegral_const_mul _ (plain_meas _),hp,hm,rest_front,mass] using h

end Bulk.Half.Fibre
