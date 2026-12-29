module

public import Bulk.MeterOne

/-! # Sparse flags after recombining the exceptional set -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Meter
open MeasureTheory Wire Classical Finset Bulk.Cubic FlagMix
open scoped ENNReal
variable {Ω : Type} [Fintype Ω] {k : ℕ} [NeZero k] {w : Ω → ℝ≥0∞}
    {v : Ω → ℝ} {Y : Ω → Mask k} {F : Finset (Vertex k)} {p q : ℝ}
open Rail
variable {ι : Type} [Fintype ι] [DecidableEq ι] {π : Perm ι} {D : Ω → Board ι k}
    {M c : ℕ} {r : ℝ} {U V : ℝ≥0∞} {I S : Finset (Vertex k)}


lemma merge (h : ∀ i, Bounded (D i) r) (hw : ∑ i, w i ≠ ∞)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (ht : Route.Tail M c r q)
    (hk : V + ENNReal.ofReal q ≤ ENNReal.ofReal (p^4))
    (G : Ω → Vertex k → Prop)
    (hs : ∀ i, w i ≠ 0 → ∀ x, ¬G i x → Supply (D i) π c x)
    (hr : ∀ I : Finset (Vertex k), (∀ x ∈ I, x ∉ F) →
      (∑ i, if ∀ x ∈ I, G i x then w i else 0) ≤ V^I.card * ∑ i, w i)
    {f : Mask k → ℝ} (hf : ∀ m, 0 ≤ f m) :
    ENNReal.ofReal (worstMean p F f) * ∑ i, w i ≤ pay w D r π M f := by
  refine mix_le h hw hp hp' ?_ hf
  intro S hS
  refine le_trans (sum_le_sum fun i _ => one (h i) hq ht S (G i)
    (fun he x _ => hs i he x)) ?_
  rw [sum_comm,ENNReal.ofReal_pow (by positivity : 0 ≤ p^4)]
  refine le_trans ?_ (mul_le_mul_left (pow_le_pow_left' hk S.card) _)
  rw [← prod_const,prod_add,sum_mul]
  refine sum_le_sum fun I hI => ?_
  rw [← mul_sum,prod_const,prod_const,mul_comm (V^I.card),mul_assoc]
  exact mul_le_mul_right (hr I fun x hx => hS x (mem_powerset.mp hI hx)) _

end Bulk.Meter
