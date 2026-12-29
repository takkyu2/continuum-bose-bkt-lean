module

public import Bulk.ShoalAdd

/-! # Dyadic continuation of the local estimate -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

lemma Savings.double (hv : IsRepulsive v) (hL : 0 < L) (hD : 0 < D) (ht : 0 < t)
    {S : Finset (Fin (n+1))} (h : Savings v L D t a b o S) (ha : 0 ≤ a) :
    Savings v L D (2*t) (2*a) (2*b) o S := by
  intro P Q
  simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  refine le_trans ?_ (sum_le_sum fun i _ => segment_bound hv hL ht hD (ENNReal.ofReal b) o P Q i)
  rw [lifted_join hv hL ht,← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_finsetSum _ (fun i _ => segment_meas hv hL ht _ _ _ _ _ i)]
  refine lintegral_mono fun Z => ?_
  have h₁ := h P Z
  have h₂ := h Z Q
  unfold toll at h₁ h₂
  refine (double_add S _ _ _ _ _ _
    (lift_free hv hL ht P Z) (lift_free hv hL ht Z Q) ha h₁ h₂).trans_eq ?_
  refine sum_congr rfl fun i _ => ?_
  rw [segment,relay,mul_add,add_assoc]

end Bulk.Shoal
