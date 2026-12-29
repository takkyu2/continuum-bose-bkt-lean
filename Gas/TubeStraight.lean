module

public import Gas.TubeLine

/-! # Straight lifted routes for the density matrix and a winding cycle -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Tube
open Disk Bath

variable {k : ℕ} {L t : ℝ} {z : Plane}

def lineCount (t : ℝ) := bound (reach t + 4)

theorem line_packed (hL : 1 ≤ L) (ht : 0 < t) (hz : ‖z‖ ≤ 2*L)
    (hk : (k:ℝ) ≤ ‖z‖) (hk' : ‖z‖ ≤ (k:ℝ)+1) (x : Plane) :
    Packed L t (lineCount t) (line x z k) := by
  intro i
  let C := line x z k
  choose u hu using fun l : Fin (k+1) => Disk.exists_torusNorm_eq (one_pos.trans_le hL) (C i - C l)
  let P (a : W) := C i + period L a - x
  let f (l : Fin (k+1)) := (false, u l 0, u l 1, (l.val:ℤ)-⌊‖P (u l)‖⌋)
  have hR := reach_pos ht
  have hC (a : Fin (k+1)) : ‖C a - x‖ ≤ 2*L :=
    (line_estimate hk hk' x a).2.trans ((Nat.cast_le.mpr
      (Nat.le_of_lt_succ a.isLt)).trans (hk.trans hz))
  refine code_bound (R := reach t + 4) _ f ?_ ?_
  · intro l hl
    have hn : ‖C i-C l+period L (u l)‖ ≤ reach t :=
      (hu l).ge.trans (Finset.mem_filter.mp hl).2
    have ha := lift_small hL hR (hC i) (hC l) hn
    refine code_mem _ (ha 0) (ha 1) (nearest_index (a := P (u l)) hR ?_ (line_estimate hk hk' x l))
    unfold P
    rw [sub_sub_sub_cancel_right,add_sub_right_comm]
    exact hn
  · intro a b h
    simp only [f,Prod.mk.injEq,true_and] at h
    obtain ⟨h₀,h₁,h⟩ := h
    have he : u a = u b := by funext i; fin_cases i <;> assumption
    rw [he] at h
    exact Fin.ext (by omega)

lemma step_norm (z : Plane) (k : ℕ) :
    ‖(((k:ℝ)+1)⁻¹) • z‖ = ‖z‖/((k:ℝ)+1) := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]

theorem line_route (hL : 1 ≤ L) (ht : 0 < t) (hz : ‖z‖ ≤ 2*L)
    (hk : (k:ℝ) ≤ ‖z‖) (hk' : ‖z‖ ≤ (k:ℝ)+1) (x : Plane) :
    Route L t (lineCount t) x (x+z) (line x z k) := by
  have hs : ‖(((k:ℝ)+1)⁻¹) • z‖ ≤ 1 :=
    (step_norm z k).le.trans ((div_le_one (by positivity)).mpr hk')
  refine ⟨by simp [line],fun i => ?_,?_,line_packed hL ht hz hk hk' x⟩
  · rw [line,line,add_sub_add_left_eq_sub,← sub_smul]
    simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
    rw [show ((i.val:ℝ)+1)/((k:ℝ)+1) - i.val/((k:ℝ)+1) = ((k:ℝ)+1)⁻¹ by ring]
    exact hs
  · rw [line,Fin.val_last,add_sub_add_left_eq_sub,
      show z - ((k:ℝ)/((k:ℝ)+1)) • z = (((k:ℝ)+1)⁻¹) • z by
        conv_lhs => lhs; rw [← one_smul ℝ z]
        rw [← sub_smul]
        congr 1
        field_simp
        ring]
    exact hs

theorem straight (hL : 1 ≤ L) (ht : 0 < t) (hz : ‖z‖ ≤ 2*L) (x : Plane) :
    ∃ C : Fin (⌊‖z‖⌋₊+1) → Plane, Route L t (lineCount t) x (x+z) C :=
  ⟨_,line_route hL ht hz (Nat.floor_le (norm_nonneg z)) (Nat.lt_floor_add_one _).le x⟩

end BoseGas2D.Gas.Tube
