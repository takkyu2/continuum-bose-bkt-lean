module

public import Bulk.BayTotal

/-! # Lower bounds grow additively under kernel composition -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}
variable {R : ℝ} {I : Finset (Fin j)} {G H : Tests j} {U : Fin j → Space → ℝ}
open Half
variable {P Q : Vec Space n} {S : Finset (Fin n)}
open RareArms Chessboard

lemma crossed {x y u v : ℝ≥0∞} (h₁ : x ≤ u) (h₂ : y ≤ v) :
    u*y + x*v ≤ x*y + u*v := by
  obtain ⟨a,rfl⟩ := exists_add_of_le h₁
  obtain ⟨b,rfl⟩ := exists_add_of_le h₂
  calc
    _ ≤ (x+a)*y + x*(y+b) + a*b := le_add_right le_rfl
    _ = _ := by ring

lemma double_sum (S : Finset (Fin n)) (f g : Fin n → ℝ≥0∞) (x y : ℝ≥0∞)
    (hx : ∀ i, x ≤ f i) (hy : ∀ i, y ≤ g i) (ha : 0 ≤ a)
    (hf : ENNReal.ofReal (1+a) * (S.card*x) ≤ ∑ i ∈ S, f i)
    (hg : ENNReal.ofReal (1+a) * (S.card*y) ≤ ∑ i ∈ S, g i) :
    ENNReal.ofReal (1+2*a) * (S.card*(x*y)) ≤ ∑ i ∈ S, f i * g i := by
  have hbase : S.card*(x*y) ≤ ∑ i ∈ S, f i * g i := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i _ => mul_le_mul' (hx i) (hy i)
  by_cases h : S.card*(x*y) = ∞
  · rw [h] at hbase; exact le_top.trans hbase
  apply (ENNReal.add_le_add_iff_right h).mp
  have he : ENNReal.ofReal (1+2*a) + 1 = ENNReal.ofReal (1+a) + ENNReal.ofReal (1+a) := by
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add (by positivity) zero_le_one,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1;ring
  have hd := add_le_add (mul_le_mul_left hf y) (mul_le_mul_right hg x)
  have hc : (∑ i ∈ S, f i)*y + x*(∑ i ∈ S, g i) ≤ S.card*(x*y) + ∑ i ∈ S, f i*g i := by
    rw [sum_mul,mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun i _ => crossed (hx i) (hy i)
  have hr := hd.trans hc
  have hz := congrArg (fun z => z*(S.card*(x*y))) he
  simp only [add_mul,one_mul] at hz
  rw [hz]
  conv_rhs => rw [add_comm]
  refine le_trans ?_ hr
  exact le_of_eq (by ring)

end Bulk.Bay
