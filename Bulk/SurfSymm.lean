module

public import Bulk.SurfFlat

/-! # Normalization and exchangeability of the projected canonical trace -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset Kernel Limit
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

lemma coeff_empty (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    coeff v L T n ∅ = ENNReal.ofReal (partitionFunction v L T n 0).re := by
  letI := flat_prob hL
  have hu (X Y : Fin n → Space) : mix ∅ X Y = X := by funext; simp [mix]
  have hn : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp only [coeff,hu,lintegral_const,measure_univ,mul_one]
  rw [trace_symHeat hL (one_div_pos.mpr hT) hv,← mul_assoc,
    ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _),one_mul,
    partitionFunction_zero hv.measurable hL hT,Complex.ofReal_re]

lemma symmetric (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (π : Perm (Fin n))
    (X Y : Fin n → Space) : symHeat v L t (X ∘ π) (Y ∘ π) = symHeat v L t X Y := by
  have he (Q : Fin n → Space) : Cut.move L ⟨π,0⟩ Q = Q ∘ π := by
    funext i
    simp [Cut.move,Unfold.period_zero]
  rw [← he,← he,symHeat_left hv hL ht,symHeat_right hL]

lemma singleton_same (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (i : Fin (n+1)) :
    coeff v L T (n+1) {i} = coeff v L T (n+1) {0} := by
  letI := flat_prob hL
  let e := Equiv.swap i (0 : Fin (n+1))
  have hm (X Y : Fin (n+1) → Space) :
      mix {i} (X ∘ e) (Y ∘ e) = mix {0} X Y ∘ e := by
    have hh (j) : e j = 0 ↔ j = i := by
      rw [← show e i = 0 from Equiv.swap_apply_left i _,e.injective.eq_iff]
    funext j
    simp [mix,hh]
  rw [coeff,coeff,cellVol,Unfold.restrict_cell_pi]
  congr 1
  rw [← BoseGas2D.Gas.lintegral_comp_relabel e]
  refine lintegral_congr fun X => ?_
  unfold law
  rw [← BoseGas2D.Gas.lintegral_comp_relabel e]
  refine lintegral_congr fun Y => ?_
  rw [hm,symmetric hv hL (one_div_pos.mpr hT)]

end Bulk.Surf
