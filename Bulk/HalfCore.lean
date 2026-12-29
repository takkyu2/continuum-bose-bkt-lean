module

public import Bulk.HalfCross
public import Bulk.HalfDyadic

/-! # The exchange bound in terms of long-time partition functions -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
open scoped ENNReal Nat
namespace Bulk.Half
open RareArms Chessboard

variable {S V : Type} [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν] {n : ℕ}
  {s : V → Set S} {c : ℝ≥0∞} {G : Matrix ν (n+1)} {U : Fin (n+1) → Matrix ν (n+1)}

variable {F : Perm (Fin (n+1)) → ℝ} {k : ℕ} {a₀ : ℝ}

lemma integrated (hf : Estimate F k a₀) [Fintype V] [DecidableEq V] (hs : Partition ν s)
    (hg : Invariant G) (hgs : star G = G) (hu : ∀ i, star (U i) = U i)
    (he : Envelope s G U c) (q : ℕ) :
    k * moment F (dyadicPow (q+2) G) + 3 * ((n+1:ℕ):ℝ≥0∞) * tr (dyadicPow (q+2) G) ≤
      (ENNReal.ofReal a₀ + Fintype.card V) * tr (dyadicPow (q+2) G) +
      3 * ∑ i, c^2 * tr (U i * U i * rest q G) := by
  let μ := ((n+1)! : ℝ≥0∞)⁻¹ • confM ν (n+1)
  have hp (A : Matrix ν (n+1)) : (∫⁻ X, plain A X ∂μ) = tr A := by
    unfold μ
    rw [lintegral_smul_measure,smul_eq_mul,plain_tr]
  have hm (A : Matrix ν (n+1)) : (∫⁻ X, marked F A X ∂μ) = moment F A := by
    unfold μ
    rw [lintegral_smul_measure,smul_eq_mul,marked_tr]
  have h := lintegral_mono (μ:=μ) (cross hf hs hg (hg.rest q) hgs hu he)
  rw [lintegral_add_left ((marked_meas F _).const_mul _),
      lintegral_add_left ((plain_meas _).const_mul _),
      lintegral_const_mul _ (marked_meas F _),lintegral_const_mul _ (plain_meas _),
      lintegral_const_mul _ (plain_meas _),lintegral_const_mul _ (Finset.measurable_fun_sum _
        fun i _ => (plain_meas _).const_mul _),lintegral_finsetSum _ fun i _ =>
          (plain_meas _).const_mul _] at h
  simpa only [lintegral_const_mul _ (plain_meas _),hp,hm,rest_front] using h

lemma one_cost (hg : Invariant G) (hgs : star G = G) {D : Matrix ν (n+1)}
    (hd : star D = D) (q : ℕ) {b : ℝ≥0∞}
    (h : tr (dyadicPow (q+2) D) ≤ b ^ (2^(q+1)) * tr (dyadicPow (q+2) G)) :
    tr (D*D*rest q G) ≤ b * tr (dyadicPow (q+2) G) := by
  have hn := Nat.one_le_two_pow (n:=q+1)
  apply Chessboard.le_of_pow_le_pow (show (2:ℕ)^(q+1) ≠ 0 by omega)
  refine (short_trace hg hgs hd q).trans ((mul_le_mul_left h _).trans (le_of_eq ?_))
  rw [mul_pow,mul_assoc,← pow_succ',Nat.sub_add_cancel hn]

lemma kernel_bound (hf : Estimate F k a₀) [Fintype V] [DecidableEq V] (hs : Partition ν s)
    (hg : Invariant G) (hgs : star G = G) (hu : ∀ i, star (U i) = U i)
    (he : Envelope s G U c) (q : ℕ) {b : ℝ≥0∞}
    (h : ∀ i, tr (dyadicPow (q+2) (U i)) ≤ b ^ (2^(q+1)) * tr (dyadicPow (q+2) G)) :
    k * moment F (dyadicPow (q+2) G) + 3 * ((n+1:ℕ):ℝ≥0∞) * tr (dyadicPow (q+2) G) ≤
      (ENNReal.ofReal a₀ + Fintype.card V + 3 * ((n+1:ℕ):ℝ≥0∞) * (c^2 * b)) *
        tr (dyadicPow (q+2) G) := by
  have hi (i) := mul_le_mul_right (one_cost hg hgs (hu i) q (h i)) (c^2)
  refine (integrated hf hs hg hgs hu he q).trans
    ((add_le_add le_rfl (mul_le_mul_right (sum_le_sum (s:=univ) (fun i _ => hi i)) _)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Bulk.Half
