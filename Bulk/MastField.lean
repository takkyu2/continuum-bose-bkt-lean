module

public import Bulk.MastBlur

/-! # The cost of one displaced segment relative to its local field -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Mast
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck Keel Basin Current Lagoon Hull
open Filter Topology Inlet Cane Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s d b x y u R A H B c δ θ C ε α η : ℝ}
    {n m j k r l : ℕ} {O : Fin m → Space} {p q o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

def factor (t s : ℝ) := penalty t s * (Cane.scale + 1)

lemma factor_pos (t s : ℝ) : 0 < factor t s := by
  have := scale_pos
  exact mul_pos (penalty_pos _ _) (by positivity)

lemma marginal_le (hL : 0 < L) (ht : 0 < t) (hR : 0 < R) (hr : 16*t ≤ R^2)
    (hs : 0 ≤ s) (O : Fin m → Space) (q : Space) :
    marginal L t (Keel.test (Far L R s O)) q ≤ ENNReal.ofReal (factor t s) * cloud L R O q := by
  refine le_trans (lintegral_mono (bound_point ht hs L R O · q)) ?_
  have hh : 0 < 2*t := by positivity
  have hb := blur hL hh hR (by linarith) O q
  rw [lintegral_const_mul _ (by fun_prop),lintegral_add_left (by fun_prop),
    lintegral_const_mul _ (by fun_prop),lintegral_hop hL hh,mul_one,
    factor,ENNReal.ofReal_mul (penalty_pos _ _).le,ENNReal.ofReal_add scale_pos.le zero_le_one,
    ENNReal.ofReal_one,mul_assoc,add_mul,one_mul]
  exact mul_le_mul_right (add_le_add hb (cover hR L O q)) _

lemma paid (hL : 0 < L) (ht : 0 < t) (hR : 0 < R) (hr : 16*t ≤ R^2)
    (hs : 0 ≤ s) (h : Separated L R O) (ha : 0 ≤ α) (hu : 0 ≤ u)
    (he : α*factor t s ≤ u*x) :
    Paid α u x L t (Keel.test (Far L R s O)) (Cane.field L R O) := by
  intro q
  refine le_trans (mul_le_mul_right (marginal_le hL ht hR hr hs O q) _) ?_
  rw [field_val h hR,← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul ha,← ENNReal.ofReal_mul hu]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal he) _

end Bulk.Mast
