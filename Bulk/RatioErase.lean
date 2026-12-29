module

public import Bulk.RatioTotal

/-! # Removing a marked fixed point -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.AddOne

open MeasureTheory Finset BoseGas2D.Gas
open scoped ENNReal Nat
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {M : S → S → ℝ≥0∞} {E : S → S → ℝ}

theorem erase (n : ℕ) (f : Stat) :
    total ν M E (n+1) (fun m b => m * f m b) =
      (n ! : ℝ≥0∞)⁻¹ * ∑ σ : Perm (Fin n), slice ν M E f (sumCongr (finRotate 1) σ) := by
  have he (i : Fin (n+1)) :
      ∑ π, solo ν M E f (Fin (n+1)) i π =
        ∑ π, solo ν M E f (Fin (n+1)) 0 π := by
    rw [← (Equiv.swap 0 i).permCongr.sum_comp]
    refine sum_congr rfl fun π _ => ?_
    have h := solo_map (ν:=ν) (M:=M) (E:=E) f _ _ (Equiv.swap 0 i) 0 π
    rwa [Equiv.swap_apply_left] at h
  rw [count_total,sum_comm]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_left_comm,BoseGas2D.Gas.Tag.sort (solo ν M E f) (solo_map f) n,
    Finset.sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos n))]
  · simp [solo,Subsingleton.elim (finRotate 1 0) (0 : Fin 1)]
  intro k _ hk
  simp [solo,hk]

end Bulk.AddOne
