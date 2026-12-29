module

public import Bulk.DilatePlane
public import Bulk.TwistModel

/-! # All individual permutation and winding sectors -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dilate

open MeasureTheory Module Set
open scoped ENNReal Pointwise

variable {b L t T ρ : ℝ} {n : ℕ} {v w : Space → ℝ≥0∞}

theorem lift (hb : 0 < b) (hv : IsRepulsive v) (hw : IsRepulsive w)
    (h : related b v w) (hL : 0 < L) (hT : 0 < T)
    (π : Perm (Fin n)) (u : Fin n → Fin 3 → ℤ) :
    liftTrace w (b*L) (T/b^2) π u = liftTrace v L T π u := by
  have hs (X : Fin n → Space) :
      (fun i => (b • X : Fin n → Space) (π i) + period (b*L) (u i)) =
      b • (fun i => X (π i) + period L (u i)) := by
    funext i
    simp only [shift,Pi.smul_apply,smul_add]
  rw [liftTrace,liftTrace,integral_cells hb]
  simp only [hs,on_plane hb hv hw h hL hT,integral_const_mul]
  rw [smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem twist (hb : 0 < b) (hv : IsRepulsive v) (hw : IsRepulsive w)
    (h : related b v w) (hL : 0 < L) (hT : 0 < T)
    (n : ℕ) (z : Space) (θ : ℝ) :
    twistedZ w (b*L) (T/b^2) n z θ = twistedZ v L T n z θ := by
  simp only [twistedZ,lift hb hv hw h hL hT]

end Bulk.Dilate
