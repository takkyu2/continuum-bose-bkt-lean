module

public import Bulk.SurfReplace
public import Bulk.SurfRow

/-! # A two-sided source comparison starts at the exact one-particle occupation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset Kernel Limit
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

lemma singletons (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    ENNReal.ofReal (spatialMoment v L T n 0) * coeff v L T (n+1) ∅ =
      ∑ i, coeff v L T (n+1) {i} := by
  simp_rw [singleton_same hv hL hT]
  rw [coeff_empty hv hL hT,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    replace_zero hv hL hT,integrate_row hv hL hT]
  have h : (((n+1)!:ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (n+1).factorial_ne_zero
  have he : ((n+1:ℕ):ℝ≥0∞)* (n ! : ℝ≥0∞) = ((n+1)!:ℝ≥0∞) := by
    rw [Nat.factorial_succ,Nat.cast_mul]
  unfold Z
  symm
  calc
    _ = ((((n+1)!:ℝ≥0∞)⁻¹ * (((n+1:ℕ):ℝ≥0∞) * (n ! : ℝ≥0∞))) *
        (ENNReal.ofReal (spatialMoment v L T n 0) * ENNReal.ofReal (partitionFunction v L T (n+1) 0).re)) := by ring
    _ = _ := by rw [he,ENNReal.inv_mul_cancel h (ENNReal.natCast_ne_top _),one_mul]

def source (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (c : ℝ≥0∞) :=
  poly c univ (coeff v L T n)

theorem occupation_le (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hs : 0 ≤ s) (n : ℕ) :
    ENNReal.ofReal (Real.exp (s*spatialMoment v L T n 0)) * Z v L T (n+1) ≤
      source v L T (n+1) (bonus s) := by
  have hz := coeff_empty hv hL hT (n+1)
  have hp := (ENNReal.ofReal_pos.mpr (Tag.partition_pos hv hL hT (n+1))).ne'
  rw [Z,← hz]
  exact jensen (moment_nonneg hv hL hT n 0) hs (by rwa [hz]) (by rw [hz];finiteness)
    (singletons hv hL hT n).le (coeff_square hv hL hT _)

end Bulk.Surf
