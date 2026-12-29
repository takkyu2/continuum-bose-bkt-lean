module

public import Gas.TubeLine

/-! # A bounded-step closed route of any given length

Advance along the vector (L/m, L/m²) on the square torus, then retrace
the steps. The two coordinates control the two carry integers separately.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace BoseGas2D.Gas.Tube
open Disk Bath

variable {k : ℕ} {L : ℝ} {m : ℤ}

def mesh (L : ℝ) : ℤ := ⌈2*L⌉

def stride (L : ℝ) (m : ℤ) : Plane :=
  WithLp.toLp 2 (fun a => if a = (0 : Fin 2) then L/m else L/m/m)

lemma mesh_size (hL : 1 ≤ L) : 2*L ≤ (mesh L:ℝ) ∧ (mesh L:ℝ) ≤ 3*L :=
  ⟨Int.le_ceil _, by unfold mesh; linarith [Int.ceil_lt_add_one (2*L)]⟩

lemma speed (hL : 1 ≤ L) (hm : 2*L ≤ (m:ℝ)) : ‖stride L m‖ ≤ 1 := by
  have h₀ : 1 ≤ (m:ℝ) := by linarith
  have hl : 0 < L := one_pos.trans_le hL
  have h : 0 < (m:ℝ) := one_pos.trans_le h₀
  have hu : L/m ≤ 1/2 := (div_le_iff₀ h).mpr (by linarith)
  have hv : L/m/m ≤ 1/2 := (div_le_iff₀ h).mpr (by linarith)
  have hs : ‖stride L m‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp [stride,Real.norm_eq_abs,abs_of_pos hl,abs_of_pos h]
    nlinarith [show (0:ℝ) ≤ L/m by positivity,show (0:ℝ) ≤ L/m/m by positivity]
  nlinarith

def height (i : Fin (k+1)) := min i.val (k+1-i.val)

def track (L : ℝ) (m : ℤ) (x : Plane) (k : ℕ) (i : Fin (k+1)) : Plane :=
  x + (height i:ℝ) • stride L m

lemma start (L : ℝ) (m : ℤ) (x : Plane) (k : ℕ) : track L m x k 0 = x := by
  simp [track,height]

lemma different (L : ℝ) (m : ℤ) (x : Plane) (i l : Fin (k+1)) :
    track L m x k i - track L m x k l =
    (((height i:ℤ) - height l : ℤ):ℝ) • stride L m := by
  rw [track,track,add_sub_add_left_eq_sub,← sub_smul]
  push_cast
  rfl

lemma stride_step (hL : 1 ≤ L) (hm : 2*L ≤ (m:ℝ)) (x : Plane) (i : Fin k) :
    ‖track L m x k i.succ - track L m x k i.castSucc‖ ≤ 1 := by
  have hu : |((height i.succ:ℤ) - height i.castSucc)| ≤ 1 := by
    simp only [abs_le,height,Fin.val_succ,Fin.val_castSucc]
    omega
  rw [different, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (show |(((height i.succ:ℤ) - height i.castSucc : ℤ):ℝ)| ≤ 1 from
    by exact_mod_cast hu) (norm_nonneg _)).trans ?_
  rw [one_mul]
  exact speed hL hm

lemma stride_end (hL : 1 ≤ L) (hm : 2*L ≤ (m:ℝ)) (x : Plane) (k : ℕ) :
    ‖x - track L m x k (Fin.last k)‖ ≤ 1 := by
  have hu : (height (Fin.last k):ℝ) ≤ 1 := by
    exact_mod_cast (by simp [height] : height (Fin.last k) ≤ 1)
  rw [norm_sub_rev,track,add_sub_cancel_left,norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans ?_
  rw [one_mul]
  exact speed hL hm

end BoseGas2D.Gas.Tube
