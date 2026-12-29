module

public import Gas.TubeStride

/-! # Counting the possible carries for the two coordinates of a returning track -/

public section
noncomputable section

namespace BoseGas2D.Gas.Tube
open Disk Bath

variable {ρ L R : ℝ} {m : ℤ} {k : ℕ}

lemma carry_real {d m p q : ℝ} (hL : 1 ≤ L) (hρ : 0 < ρ) (hR : 0 < R)
    (hm : 2*L ≤ m) (hu : m ≤ 3*L) (hd : |d| ≤ 2*ρ*L^2)
    (h₀ : |d*(L/m) + L*p| ≤ R) (h₁ : |d*(L/m/m) + L*q| ≤ R) :
    |d+m*p| ≤ 3*R ∧ |p-m*q| ≤ 6*R ∧ |q| ≤ 3*R+2*ρ := by
  have hl : 0 < L := one_pos.trans_le hL
  have hm1 : 1 ≤ m := by linarith
  have hm0 := one_pos.trans_le hm1
  have hx : |d + m*p| ≤ 3*R := by
    rw [show d+m*p = (d*(L/m)+L*p) * m / L by field_simp,abs_div,abs_mul,
      abs_of_pos hl,abs_of_pos hm0,div_le_iff₀ hl]
    exact (mul_le_mul h₀ hu hm0.le hR.le).trans_eq (by ring)
  have hy : |d/m + m*q| ≤ 3*R := by
    rw [show d/m+m*q = (d*(L/m/m)+L*q) * m / L by field_simp,abs_div,abs_mul,
      abs_of_pos hl,abs_of_pos hm0,div_le_iff₀ hl]
    exact (mul_le_mul h₁ hu hm0.le hR.le).trans_eq (by ring)
  have divm (a b : ℝ) (ha : |a| ≤ b) : |a/m| ≤ b := by
    rw [abs_div,abs_of_pos hm0,div_le_iff₀ hm0]
    exact ha.trans (le_mul_of_one_le_right (le_trans (abs_nonneg a) ha) hm1)
  refine ⟨hx,?_,?_⟩
  · have hs := abs_sub ( (d + m*p) / m ) (d/m + m*q)
    rw [show (d+m*p)/m - (d/m+m*q) = p-m*q by field_simp; ring] at hs
    linarith [divm _ _ hx]
  · have hb : |d/m^2| ≤ 2*ρ := by
      rw [abs_div,abs_of_pos (sq_pos_of_pos hm0),div_le_iff₀ (sq_pos_of_pos hm0)]
      exact hd.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hs := abs_sub ((d/m + m*q)/m) (d/m^2)
    rw [show (d/m+m*q)/m - d/m^2 = q by field_simp; ring] at hs
    exact hs.trans (add_le_add (divm _ _ hy) hb)

lemma carry (hL : 1 ≤ L) (hρ : 0 < ρ) (hR : 0 < R)
    (hm : 2*L ≤ (m:ℝ)) (hu : (m:ℝ) ≤ 3*L)
    {d : ℤ} (hd : |(d:ℝ)| ≤ 2*ρ*L^2) {u : W}
    (h : ‖(d:ℝ) • stride L m + period L u‖ ≤ R) :
    |((d+m*u 0 : ℤ):ℝ)| ≤ 3*R ∧ |((u 0-m*u 1 : ℤ):ℝ)| ≤ 6*R ∧ |(u 1:ℝ)| ≤ 3*R+2*ρ := by
  have hc (i : Fin 2) : |(d:ℝ) * stride L m i + L * (u i : ℝ)| ≤ R := by
    simpa only [Real.norm_eq_abs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,Disk.period_apply]
      using (PiLp.norm_apply_le ((d:ℝ) • stride L m + period L u) i).trans h
  push_cast
  refine carry_real hL hρ hR hm hu hd ?_ ?_
  · simpa [stride] using hc 0
  · simpa [stride] using hc 1

end BoseGas2D.Gas.Tube
