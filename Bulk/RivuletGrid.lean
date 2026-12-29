module

public import Bulk.RivuletShape

/-! # Paying for a cycle with a tagged particle count and a distant-bridge error -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rivulet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}

variable {q : ℕ}

def expense (k : ℕ) (s T : ℝ) (v : Space → ℝ≥0∞) :=
  ((k:ℝ≥0∞) * ENNReal.ofReal (Brook.rate s v)) * ENNReal.ofReal (1/T)

def charge (i k : ℕ) (a b : ℝ) :=
  (ENNReal.ofReal Brook.G^2)^i * ENNReal.ofReal (Real.exp (2*b+k*a))

theorem Shape.grid (w : Shape v L T s ε o q i) (hW : Measurable W) (hp : Periodic L W)
    (hw : ∀ x, 1 ≤ ENNReal.ofReal (Real.exp a)*W x)
    (hb : 0 ≤ b) (hb' : 2⁻¹ * ((i*q:ℕ) * (1/T * Brook.bill s T v (i*q))) ≤ b)
    (m n : ℕ) :
    ENNReal.ofReal b * Inlet.trace L (n+1) (factors W) (meshMap w.valid w.period (1/T) (n+1) (fine m)) ≤
      expense (i*q) s T v *
        (Inlet.trace L (n+1) (mark W (disk L (4*Brook.radius s) o))
          (meshMap w.valid w.period (1/T) (n+1) (fine m)) +
          ENNReal.ofReal ε * extra L (1/T) (Brook.radius s) W o n
            (meshMap w.valid w.period (1/T) n (fine m))) +
        charge i (i*q) a b * Inlet.trace L (n+1+i*q) (mark W (disk L (Brook.radius s) o))
          (meshMap w.valid w.period (1/T) (n+1+i*q) (fine m)) := by
  let l := cutoff w.valid w.period
  have hx := w.setup m
  have hy := Estuary.combined hx hW hw hb hb' (show 0 < i by have := w.long;omega)
    (Nat.mul_assoc i q (m+1)) l (n+1)
  have hr : Wide (Brook.radius s) (duration (1/T/(fine m+1)) (fine m)) ε := by
    rw [timing];exact w.roomy
  have hz := time_sum w.valid w.period hx.fit.step w.small hr w.pos hW hp l n o
  rw [timing,first_pin w.valid w.period hx.fit.step hW hp] at hz
  rw [first_base w.valid w.period hx.fit.step hW hp,first_pin w.valid w.period hx.fit.step hW hp] at hy
  refine hy.trans (add_le_add (le_trans (mul_le_mul_right hz _) (le_of_eq ?_)) le_rfl)
  rw [expense,mul_assoc _ (ENNReal.ofReal (1/T))]
  <;> rfl

end Bulk.Rivulet
