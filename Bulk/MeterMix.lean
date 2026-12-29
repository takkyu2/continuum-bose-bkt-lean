module

public import Bulk.MeterWeight

/-! # Mixtures over the exceptional rows and their independent colors -/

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


def weight (w : Ω → ℝ≥0∞) (D : Ω → Board ι k) (r : ℝ) (π : Perm ι)
    (x : Ω × (ι → Route.Paint)) :=
  w x.1 * ENNReal.ofReal (Route.draw (palette (D x.1) r π) x.2)

def outcome (D : Ω → Board ι k) (π : Perm ι) (M : ℕ)
    (x : Ω × (ι → Route.Paint)) := flag (D x.1) π M x.2

def pay (w : Ω → ℝ≥0∞) (D : Ω → Board ι k) (r : ℝ) (π : Perm ι) (M : ℕ)
    (f : Mask k → ℝ) :=
  ∑ i, w i * ENNReal.ofReal (bits (D i) r π M f)

lemma same (h : ∀ i, Bounded (D i) r) (π : Perm ι) (M : ℕ)
    {f : Mask k → ℝ} (hf : ∀ m, 0 ≤ f m) :
    eval (weight w D r π) (outcome D π M) f = pay w D r π M f := by
  rw [eval,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have ht := (h i).law π
  rw [bits,avg,ENNReal.ofReal_sum_of_nonneg (fun c _ => mul_nonneg (ht.nn c) (hf _)),mul_sum]
  exact sum_congr rfl fun c _ => by rw [ENNReal.ofReal_mul (ht.nn c),← mul_assoc];rfl

lemma mass (h : ∀ i, Bounded (D i) r) (π : Perm ι) :
    ∑ x, weight w D r π x = ∑ i, w i := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have ht := (h i).law π
  simp only [weight,← mul_sum]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => ht.nn c),ht.prob,ENNReal.ofReal_one,mul_one]

end Bulk.Meter
