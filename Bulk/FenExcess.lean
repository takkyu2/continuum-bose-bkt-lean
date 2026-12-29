module

public import Bulk.FenRemove

/-! # Summing over the possible sets of overfull balls -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fen
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin Marsh Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}

lemma penalty_meas (L R a K : ℝ) (O : Fin m → Space) (S : Finset (Fin m)) (n : ℕ) :
    Measurable (penalty L R a K O S (n:=n)) := by
  unfold penalty fac
  have := pop_meas L R (selectB O S) n
  fun_prop

lemma pay_one (h : Separated L R O) (hR : 0 < R) (ha : 0 ≤ a) (S : Finset (Fin m))
    (hz : laplace v L T (2*a) (Cane.field L R (selectB O S)) n ≤
      fac (2*a*(S.card*K))*Surf.Z v L T n) :
    mass v L (1/T) (penalty L R a K O S (n:=n)) ≤ Surf.Z v L T n := by
  rw [fac_shift] at hz
  refine le_trans ?_ hz
  unfold mass laplace mean
  rw [mul_left_comm (fac _),← lintegral_const_mul' _ _ (fac_fin _)]
  refine mul_le_mul_right (lintegral_mono fun P => ?_) _
  change penalty L R a K O S P * _ ≤ fac _ * (fac (2*a * ∑ i, Cane.field L R (selectB O S) (P i)) * _)
  rw [penalty,← mul_assoc,fac_mul]
  refine mul_le_mul_left (fac_le.mpr ?_) _
  linarith [mul_le_mul_of_nonneg_left (pop_cloud (smaller h S) hR P) ha]

lemma pay_sum (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : Separated L R O) (hR : 0 < R) (ha : 0 ≤ a)
    (hz : ∀ S : Finset (Fin m), laplace v L T (2*a) (Cane.field L R (selectB O S)) n ≤
      fac (2*a*(S.card*K))*Surf.Z v L T n) :
    mass v L (1/T) (fun P : Vec Space n => ∑ S, penalty L R a K O S P) ≤ 2^m * Surf.Z v L T n := by
  have hm (S : Finset (Fin m)) : Measurable (fun P : Vec Space n =>
      penalty L R a K O S P * symHeat v L (1/T) P P) :=
    (penalty_meas _ _ _ _ _ _ _).mul (phys_meas hv hL (one_div_pos.mpr hT)
      measurable_id measurable_id)
  simp only [mass,mean,sum_mul]
  rw [lintegral_finsetSum _ (fun S _ => hm S),mul_sum]
  refine le_trans (sum_le_sum fun S _ => pay_one h hR ha S (hz S)) (le_of_eq ?_)
  rw [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul]
  simp

end Bulk.Fen
