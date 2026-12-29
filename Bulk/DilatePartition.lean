module

public import Bulk.DilateMark
public import Bulk.TwistFormula

/-! # Equality of the canonical law and stiffness -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dilate

open MeasureTheory Module Set
open scoped ENNReal Pointwise

variable {b L t T ρ : ℝ} {n : ℕ} {v w : Space → ℝ≥0∞}

theorem partition (hb : 0 < b) (hv : IsRepulsive v) (hw : IsRepulsive w)
    (h : related b v w) (hL : 0 < L) (hT : 0 < T)
    (n : ℕ) (θ : ℝ) :
    partitionFunction w (b*L) (T/b^2) n θ = partitionFunction v L T n θ := by
  rw [← (Vector.directional hw (mul_pos hb hL) (by positivity : 0 < T/b^2) n).2.1 θ,
    ← (Vector.directional hv hL hT n).2.1 θ,twist hb hv hw h hL hT]

theorem average (hb : 0 < b) (hv : IsRepulsive v) (hw : IsRepulsive w)
    (h : related b v w) (hL : 0 < L) (hT : 0 < T) (n : ℕ)
    (F : Perm (Fin n) → (Fin n → Fin 3 → ℤ) → ℝ) :
    boseMean w (b*L) (T/b^2) n F = boseMean v L T n F := by
  simp only [boseMean,lift hb hv hw h hL hT,partition hb hv hw h hL hT]

theorem response (hb : 0 < b) (hv : IsRepulsive v) (hw : IsRepulsive w)
    (h : related b v w) (hL : 0 < L) (hT : 0 < T)
    (n : ℕ) (z : Space) :
    stiffness w (b*L) (T/b^2) n z = stiffness v L T n z := by
  rw [Vector.stiffness_eq hw (mul_pos hb hL) (by positivity),
    Vector.stiffness_eq hv hL hT,average hb hv hw h hL hT,
    show (b*L)^2*(T/b^2) = L^2*T by field_simp]

theorem first (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    superfluidFraction v L T n = stiffness v L T n (WithLp.toLp 2 ![1,0,0]) := by
  norm_num [superfluidFraction,stiffness,(Vector.directional hv hL hT n).2.1]

theorem fraction (hb : 0 < b) (hv : IsRepulsive v) (hw : IsRepulsive w)
    (h : related b v w) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    superfluidFraction w (b*L) (T/b^2) n = superfluidFraction v L T n := by
  rw [first hv hL hT,first hw (mul_pos hb hL) (by positivity),response hb hv hw h hL hT]

end Bulk.Dilate
