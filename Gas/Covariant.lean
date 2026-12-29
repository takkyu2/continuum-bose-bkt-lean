module

public import Gas.Reflection

/-! # Diagonal conjugation of products and their symmetrizations -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Gauge
open RareArms Chessboard

def E (x : ℝ) := ENNReal.ofReal (Real.exp x)

lemma E_add (x y : ℝ) : E (x+y) = E x * E y := by
  rw [E,Real.exp_add,ENNReal.ofReal_mul (by positivity)]; rfl

lemma E_le {x y : ℝ} (h : x ≤ y) : E x ≤ E y :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)

lemma E_zero : E 0 = 1 := by simp [E]
lemma E_fin (x : ℝ) : E x ≠ ⊤ := ENNReal.ofReal_ne_top

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] {n : ℕ}

def Related (g : (Fin n → Y) → ℝ) (A B : ConfKer ν n) :=
  ∀ X Z, A.val X Z = E (g X - g Z) * B.val X Z

variable {g : (Fin n → Y) → ℝ} {A B : ConfKer ν n}

lemma Related.pow (h : Related g A B) (p : ℕ) : Related g (dyadicPow p A) (dyadicPow p B) := by
  induction p with
  | zero => exact h
  | succ p ih =>
    intro X Z
    rw [square,square,mul_val,mul_val,← lintegral_const_mul' _ _ (E_fin _)]
    refine lintegral_congr fun U => ?_
    rw [ih X U,ih U Z,mul_mul_mul_comm,← E_add]
    rw [show g X - g U + (g U - g Z) = g X - g Z by ring]

omit [SigmaFinite ν] in
lemma Related.average (h : Related g A B) (hg : ∀ π : Equiv.Perm (Fin n), ∀ X, g (X ∘ π) = g X)
    (X Z : Fin n → Y) : avg A X Z = E (g X - g Z) * avg B X Z := by
  unfold avg
  rw [mul_left_comm (E _),Finset.mul_sum (a := E _)]
  congr 1
  exact Finset.sum_congr rfl fun π _ => by rw [h X _,hg]

/-- A potential paid before the free step only changes by an endpoint factor on reversal. -/
lemma reverse_le {D : ℝ≥0∞} (h : Related g A (star A))
    (hg : ∀ π : Equiv.Perm (Fin n), ∀ X, g (X ∘ π) = g X)
    (hd : ∀ X Z, E (g X - g Z) ≤ D) (p : ℕ) (X Z : Fin n → Y) :
    avg (dyadicPow p A) X Z ≤ D * avg (dyadicPow p A) Z X := by
  have ha := (h.pow p).average hg X Z
  rw [← star_power, avg_star] at ha
  exact ha.trans_le (mul_le_mul_left (hd X Z) _)

def line (A : ConfKer ν n) (X : Fin n → Y) : ℝ≥0∞ :=
  ∫⁻ U, avg A X U * avg A X U ∂confM ν n

lemma line_eq (A : ConfKer ν n) (X : Fin n → Y) : line A X = avg (A * star A) X X := by
  rw [avg_mul]
  simp_rw [avg_star]
  rfl

lemma line_measurable (A : ConfKer ν n) : Measurable (line A) := by
  simp_rw [funext (line_eq A)]
  exact measurable_avg _ measurable_id measurable_id

lemma line_relabel (A : ConfKer ν n) (π : Equiv.Perm (Fin n)) (X : Fin n → Y) :
    line A (X ∘ π) = line A X := by
  unfold line; simp_rw [avg_left]

lemma trace_line (A : ConfKer ν n) :
    (∫⁻ X, line A X ∂confM ν n) = symTr (A * star A) := by
  rw [symTr_mul, star_star]
  rfl

end BoseGas2D.Gas.Gauge
