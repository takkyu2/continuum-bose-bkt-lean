module

public import Bulk.ShoalCost

/-! # The motion of a singled-out path in the interacting integral -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut ContactBound
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

def distance (I : Finset (Fin j)) (D : ℝ) (o : Space) (w : Fin (j+1) → Space) :=
  gate I (fun _ => charge D o) w

lemma distance_meas (I : Finset (Fin j)) (D : ℝ) (o : Space) :
    Measurable (distance I D o) := gate_meas I (fun _ => charge_meas _ _)

lemma distance_bound (hh : 0 < h) (hD : 0 < D) (hi : Interior h I) (o p q : Space) :
    armIntegral h p q (distance I D o) ≤
    I.card * drift D (duration h j) o p q * walk (duration h j) p q := by
  unfold distance
  rw [gate_eq I (fun _ => charge_meas _ _),mul_assoc,mul_comm (drift _ _ _ _ _),
    ← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun r hr => at_slice hh hD hi hr o p q

lemma without_one (hv : IsRepulsive v) (L : ℝ) (hh : 0 < h) (m : ℕ)
    (p q : Space) (W : Paths n j) (Q : Vec Space n)
    {f : (Fin (j+1) → Space) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ F : Fin j → Space, pathWeight (energy v L m) h (put (put p F) W) (put q Q) *
        f (put p F)) ≤ pathWeight (energy v L m) h W Q * armIntegral h p q f := by
  rw [arm_eq h p q hf,← lintegral_const_mul]
  · refine lintegral_mono fun F => ?_
    have h₁ : keep v L h m W (put p F) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (by linarith) (sum_nonneg fun i _ => field_nonneg _ _ _ _ _)))
    rw [keep_split,mul_assoc]
    exact mul_le_mul_right (mul_le_mul_left ((mul_le_mul_right h₁ _).trans_eq (mul_one _)) _) _
  exact (Unfold.measurable_legKernel_heat h (measurable_consPoint p _) measurable_const).mul
    (hf.comp (measurable_consPoint p _))

end Bulk.Shoal
