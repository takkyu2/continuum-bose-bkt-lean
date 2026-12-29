module

public import Bulk.ShoalSegment

/-! # Adding the interaction deficits at a midpoint -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

lemma double_add (S : Finset (Fin n)) (f g p q : Fin n → ℝ≥0∞) (x y : ℝ≥0∞)
    (hx : ∀ i, x ≤ f i) (hy : ∀ i, y ≤ g i) (ha : 0 ≤ a)
    (hf : ENNReal.ofReal (1+a) * (S.card*x) ≤ ∑ i ∈ S, (1 + p i)*f i)
    (hg : ENNReal.ofReal (1+a) * (S.card*y) ≤ ∑ i ∈ S, (1 + q i)*g i) :
    ENNReal.ofReal (1+2*a) * (S.card*(x*y)) ≤ ∑ i ∈ S, (1 + p i + q i)*(f i * g i) := by
  have hbase : S.card*(x*y) ≤ ∑ i ∈ S, (1 + p i + q i)*(f i * g i) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i _ => (mul_le_mul' (hx i) (hy i)).trans (by
      simpa using mul_le_mul_left (show 1 ≤ 1+p i+q i from le_add_right (le_add_right le_rfl)) (f i*g i))
  by_cases h : S.card*(x*y) = ∞
  · rw [h] at hbase; exact le_top.trans hbase
  apply (ENNReal.add_le_add_iff_right h).mp
  have he : ENNReal.ofReal (1+2*a) + 1 = ENNReal.ofReal (1+a) + ENNReal.ofReal (1+a) := by
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add (by positivity) zero_le_one,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1;ring
  have hd := add_le_add (mul_le_mul_left hf y) (mul_le_mul_right hg x)
  have hc : (∑ i ∈ S, (1+p i)*f i)*y + x*(∑ i ∈ S, (1+q i)*g i) ≤ S.card*(x*y) + ∑ i ∈ S, (1+p i+q i)*(f i*g i) := by
    rw [sum_mul,mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hp := mul_le_mul_right (mul_le_mul_right (hy i) (f i)) (p i)
    have hq := mul_le_mul_right (mul_le_mul_left (hx i) (g i)) (q i)
    refine le_trans (le_of_eq ?_) ((add_le_add (crossed (hx i) (hy i)) (add_le_add hp hq)).trans_eq ?_)
    all_goals ring
  have hr := hd.trans hc
  have hz := congrArg (fun z => z*(S.card*(x*y))) he
  simp only [add_mul,one_mul] at hz
  rw [hz]
  conv_rhs => rw [add_comm]
  refine le_trans ?_ hr
  exact le_of_eq (by ring)

end Bulk.Shoal
