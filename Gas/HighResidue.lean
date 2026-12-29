module

public import Gas.HighBoost

/-! # Small representatives for windings modulo the particle number -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Disk

variable {n : ℕ}

lemma representative {I : Type} {D s : ℝ} (hn : 0 < n)
    {w : I → ℤ} (hw : ∀ i, |(w i:ℝ)| ≤ s)
    (h : s ≤ D ∨ (n:ℝ) ≤ D ∨ ∃ u : I → ℤ, ∀ i, |((w-n • u) i:ℝ)| ≤ D) :
    ∃ r u : I → ℤ, w = r + n • u ∧ ∀ i, |(r i:ℝ)| ≤ min D s := by
  rcases le_or_gt s D with hl | hl
  · exact ⟨w,0,by simp,fun i => le_min ((hw i).trans hl) (hw i)⟩
  rw [min_eq_left hl.le]
  rcases h with h|h|⟨u,hu⟩
  · exact (hl.not_ge h).elim
  · have hn' : (0:ℤ) < n := by exact_mod_cast hn
    refine ⟨fun i => w i % n,fun i => w i / n,?_,fun i => ?_⟩
    · funext i
      rw [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul]
      exact (Int.emod_add_mul_ediv _ _).symm
    · have hn₀ := Int.emod_nonneg (w i) hn'.ne'
      have hlt := Int.emod_lt_of_pos (w i) hn'
      rw [abs_of_nonneg (by exact_mod_cast hn₀)]
      exact le_trans (by exact_mod_cast hlt.le) h
  · exact ⟨w-n • u,u,(sub_add_cancel _ _).symm,hu⟩

lemma boost_lower {ρ L T a c K s : ℝ} (hρ : 1 ≤ ρ) (hL : 0 < L)
    (hT : 0 < T) (hn : 0 < n) (hl : ρ*L^2/2 ≤ n) (ha : 0 < a) (hc : 0 < c) (hK : 0 < K)
    (h : ∀ r : Fin 2 → ℤ, ∀ t : ℝ, t ≤ a*(ρ/T) → (∀ i, |(r i:ℝ)| ≤ t) →
      c * Real.exp (-(K*t^2/(ρ/T))) / (ρ/T) ≤ windProb ρ L T n r)
    {w : Fin 2 → ℤ} (hw : ∀ i, |(w i:ℝ)| ≤ s)
    (hrep : s ≤ a*(ρ/T) ∨ (n:ℝ) ≤ a*(ρ/T) ∨
      ∃ u : Fin 2 → ℤ, ∀ i, |((w-n • u) i:ℝ)| ≤ a*(ρ/T)) :
    c * Real.exp (-((K+1)*s^2/(ρ/T))) / (ρ/T) ≤ windProb ρ L T n w := by
  obtain ⟨r,u,he,hr⟩ := representative hn hw hrep
  have hp := one_pos.trans_le hρ
  let t := min (a*(ρ/T)) s
  have ht : 0 ≤ t := (abs_nonneg _).trans (hr 0)
  have hh := h r t (min_le_left _ _) hr
  have hw' : radiusSq w ≤ 2*s^2 := by
    unfold radiusSq
    have h₀ := pow_le_pow_left₀ (abs_nonneg _) (hw 0) 2
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hw 1) 2
    rw [sq_abs] at h₀ h₁
    linarith
  have he' : (radiusSq w - radiusSq r) * T * L^2 / (4*n) ≤ s^2/(ρ/T) := by
    have h0 : 0 ≤ radiusSq r := by unfold radiusSq;positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ 2*s^2 * T * L^2 * (ρ/T) := by gcongr;linarith
      _ = s^2 * (2*ρ*L^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
  rw [he,boost_prob hρ hL hT hn,tiltCost,← he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
  rw [← mul_div_assoc,mul_left_comm (Real.exp _),← Real.exp_add]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) hc.le) (by positivity)
  rw [add_mul,one_mul,add_div]
  have hts : K*t^2/(ρ/T) ≤ K*s^2/(ρ/T) := by
    have ht' : t ≤ s := min_le_right _ _
    gcongr
  linarith

end BoseGas2D.Gas.Disk
