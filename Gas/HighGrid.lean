module

public import Gas.HighBoost

/-! # A square of translates by the particle number -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Disk

open MeasureTheory Fourier
variable {ρ L T B : ℝ} {n m : ℕ}

abbrev Mesh (m : ℕ) := Fin 2 → Fin (m+1)

def sites (n m : ℕ) (i : Mesh m) := n • (fun a => (i a : ℤ))

lemma sites_inj (hn : 0 < n) (m : ℕ) : Function.Injective (sites n m) := by
  intro i j h
  funext a
  have hh := congrFun h a
  have h₀ : (n:ℤ) ≠ 0 := by positivity
  simp only [sites,Pi.smul_apply,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply] at hh
  exact Fin.ext (by exact_mod_cast (mul_left_cancel₀ h₀ hh))

lemma mesh_card (m : ℕ) : (Fintype.card (Mesh m):ℝ) = ((m:ℝ)+1)^2 := by
  simp [Mesh,Fintype.card_fun]

lemma sites_close (hB : 0 < B) (hn : 0 < n) (hm : (m:ℝ)*n ≤ √B)
    (i j : Mesh m) : radiusSq (sites n m i - sites n m j) ≤ 2*B := by
  have h (a : Fin 2) : ((sites n m i a:ℝ) - sites n m j a)^2 ≤ B := by
    rw [← Real.sq_sqrt hB.le]
    rw [sq_le_sq,abs_of_nonneg (Real.sqrt_nonneg _)]
    refine le_trans ?_ hm
    have hi : (i a:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (i a).isLt
    have hj : (j a:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (j a).isLt
    simp only [sites,Pi.smul_apply,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,
      Int.cast_mul,Int.cast_natCast]
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_comm (m:ℝ)]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨by linarith [show (0:ℝ) ≤ (j a).val by positivity],
      by linarith [show (0:ℝ) ≤ (i a).val by positivity]⟩) (by positivity)
  simp only [radiusSq,Pi.sub_apply,Int.cast_sub]
  linarith [h 0,h 1]

lemma sites_lower (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (hn : 0 < n)
    (hl : ρ*L^2/2 ≤ n) (hm : (m:ℝ)*n ≤ √(ρ/T)) (i j : Mesh m) :
    Real.exp (-1)*windProb ρ L T n 0 ≤ windProb ρ L T n (sites n m i - sites n m j) := by
  have hρp := one_pos.trans_le hρ
  have hh := sites_close (by positivity : 0 < ρ/T) hn hm i j
  let u := fun a => (i a:ℤ) - j a
  have hd : sites n m i - sites n m j = 0 + n • u := by
    rw [zero_add,sites,sites,← smul_sub]
    rfl
  rw [hd,boost_prob hρ hL hT hn,tiltCost,← hd]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (prob_pos hρ hL hT n _)
  have h0 : radiusSq 0 = 0 := by simp [radiusSq]
  rw [h0,sub_zero,neg_le_neg_iff,div_le_iff₀ (by positivity)]
  calc _ ≤ 2*(ρ/T)*T*L^2 := by gcongr
    _ = 2*ρ*L^2 := by field_simp
    _ ≤ _ := by linarith

end BoseGas2D.Gas.Disk
