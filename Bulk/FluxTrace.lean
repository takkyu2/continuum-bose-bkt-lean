module

public import Bulk.FluxCross

/-! # The winding-dependent trace comparison on the torus -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Flux
open MeasureTheory RareArms Chessboard Kernel Block Finset
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}


lemma point_meas (L : ℝ) (R : Cover n) (π : Perm (Fin n)) (f : Wind → ℝ≥0∞) :
    Measurable (fun X => point L R X π f) :=
  Measurable.tsum fun u => (R.measurable_comp measurable_id
    ((addLift_meas L u).comp (measurable_relabel π measurable_id))).mul_const _

lemma observe_meas (L : ℝ) (F : Test n) (R : Cover n) : Measurable (observe L F R) :=
  Finset.measurable_fun_sum _ fun π _ => point_meas _ _ π _

def weighted (L : ℝ) (F : Test n) (R : Cover n) : ℝ≥0∞ :=
  (n ! : ℝ≥0∞)⁻¹ * ∫⁻ X, observe L F R X ∂confM (box L) n

variable {V : Type} [Fintype V] [DecidableEq V] {s : V → Set Space}
  {G : Cover (n+1)} {U : Fin (n+1) → Cover (n+1)} {c₀ : ℝ≥0∞} {F : Test (n+1)}

set_option maxHeartbeats 800000 in
lemma integrated (hf : ∀ w, Estimate (F w) k a) (hs : Partition (box L) s)
    (hL : 0 < L) (hg : Invariant G)
    (hgs : star G = G) (hus : ∀ i, star (U i) = U i)
    (hgp : Periodic L G) (hup : ∀ i, Periodic L (U i))
    (he : Envelope s G U c₀) (q : ℕ) :
    k * weighted L F (dyadicPow (q+2) G) +
      3 * ((n+1:ℕ):ℝ≥0∞) * tr (dyadicPow (q+2) (wrap L G)) ≤
      (ENNReal.ofReal a + Fintype.card V) * tr (dyadicPow (q+2) (wrap L G)) +
      3 * ∑ i, c₀^2 * tr (wrap L (U i) * wrap L (U i) * rest q (wrap L G)) := by
  let μ := ((n+1)! : ℝ≥0∞)⁻¹ • confM (box L) (n+1)
  have hp (A : BoxKer L (n+1)) : (∫⁻ X, plain A X ∂μ) = tr A := by
    unfold μ
    rw [lintegral_smul_measure,smul_eq_mul,plain_tr]
  have hm (A : Cover (n+1)) : (∫⁻ X, observe L F A X ∂μ) = weighted L F A := by
    unfold μ
    rw [lintegral_smul_measure,smul_eq_mul,weighted]
  have hr : Periodic L (rest q G) := (wrap_pw hL hgp _).1
  have hw : wrap L (rest q G) = rest q (wrap L G) := (wrap_pw hL hgp _).2
  have ht {A : Cover (n+1)} (ha : Periodic L A) :
      wrap L (A*A*rest q G) = wrap L A * wrap L A * rest q (wrap L G) := by
    rw [wrap_mul hL (ha.mul ha) hr,wrap_mul hL ha ha,hw]
  have h := lintegral_mono (μ:=μ) (cross hf hs hL hg (hg.rest q) hgs hus hgp hr hup he)
  rw [lintegral_add_left ((observe_meas L F _).const_mul _),
      lintegral_add_left ((plain_meas _).const_mul _),
      lintegral_const_mul _ (observe_meas L F _),lintegral_const_mul _ (plain_meas _),
      lintegral_const_mul _ (plain_meas _),lintegral_const_mul _ (Finset.measurable_fun_sum _
        fun i _ => (plain_meas _).const_mul _),lintegral_finsetSum _ fun i _ =>
          (plain_meas _).const_mul _] at h
  simp only [lintegral_const_mul _ (plain_meas _),hp,hm,ht hgp,ht (hup _)] at h
  simpa only [rest_front] using h

lemma kernel_bound (hf : ∀ w, Estimate (F w) k a) (hs : Partition (box L) s)
    (hL : 0 < L) (hg : Invariant G) (hgs : star G = G) (hus : ∀ i, star (U i) = U i)
    (hgp : Periodic L G) (hup : ∀ i, Periodic L (U i))
    (he : Envelope s G U c₀) (q : ℕ) {b : ℝ≥0∞}
    (hwg : Invariant (wrap L G)) (hwgs : star (wrap L G) = wrap L G)
    (hwu : ∀ i, star (wrap L (U i)) = wrap L (U i))
    (h : ∀ i, tr (dyadicPow (q+2) (wrap L (U i))) ≤ b ^ (2^(q+1)) *
      tr (dyadicPow (q+2) (wrap L G))) :
    k * weighted L F (dyadicPow (q+2) G) + 3 * ((n+1:ℕ):ℝ≥0∞) * tr (dyadicPow (q+2) (wrap L G)) ≤
      (ENNReal.ofReal a + Fintype.card V + 3 * ((n+1:ℕ):ℝ≥0∞) * (c₀^2 * b)) *
        tr (dyadicPow (q+2) (wrap L G)) := by
  have hi (i) := mul_le_mul_right (one_cost hwg hwgs (hwu i) q (h i)) (c₀^2)
  refine (integrated hf hs hL hg hgs hus hgp hup he q).trans
    ((add_le_add le_rfl (mul_le_mul_right (sum_le_sum (s:=univ) (fun i _ => hi i)) _)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Bulk.Half.Flux
