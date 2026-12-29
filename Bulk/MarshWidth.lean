module

public import Bulk.MarshRate

/-! # The excursion length and the packing radius can be chosen independently of the volume -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Marsh
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}

lemma width (hd : 0 < d) (hA : 4 ≤ A) (hk : k*(d*(1/T)) ≤ 2) :
    8*(k*(1/T)) ≤ (A/√d)^2 := by
  rw [div_pow,Real.sq_sqrt hd.le,le_div_iff₀ hd]
  nlinarith

lemma fit (hd : 0 < d) (hT : 0 < T) (hA : 4 ≤ A) (he : 0 < ε)
    (hθ : θ ≤ 1) (hε : θ ≤ (ε/2)^2) (hc : (√T)^3 ≤ θ*d) (hd' : d ≤ 1)
    (hk : k*(d*(1/T)) ≤ 2) (hm : 0 < m) :
    (k:ℝ) ≤ ε*(m*(d*(A/√d)^3)) := by
  have h₁ : √T ≤ 1 := by
    by_contra! hh
    have hl := mul_le_mul hθ hd' hd.le zero_le_one
    have hp := one_lt_pow₀ hh (by decide : (3:ℕ) ≠ 0)
    linarith
  have h₂ : T^2 ≤ θ*d := by
    convert le_trans (mul_le_of_le_one_right (pow_nonneg (Real.sqrt_nonneg T) 3) h₁) hc using 1
    rw [← pow_succ,show (3+1:ℕ)=2*2 from rfl,pow_mul,Real.sq_sqrt hT.le]
  have h₃ : T ≤ ε/2 * √d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hd.le]
    exact h₂.trans (mul_le_mul_of_nonneg_right hε hd.le)
  have h₄ : k*d ≤ 2*T := by
    rw [show k*(d*(1/T))=k*d/T by ring] at hk
    exact (div_le_iff₀ hT).mp hk
  rw [cubed hd,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have h₅ : k*√d ≤ ε := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hd)
    rw [mul_assoc,← sq,Real.sq_sqrt hd.le];linarith
  rw [← mul_assoc ε]
  exact h₅.trans (le_trans (le_mul_of_one_le_right he.le (by exact_mod_cast hm : (1:ℝ) ≤ m))
    (le_mul_of_one_le_right (by positivity : 0 ≤ ε*m) (one_le_pow₀ (n:=3) (by linarith : 1 ≤ A))))

lemma thermal (he : 0 < ε) (hη : 0 < η) (hu : η ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ ≤ (ε/2)^2 ∧ ∀ d T : ℝ, 0 < d → (√T)^3 ≤ θ*d →
        critical*(√T)^3 ≤ η^2*d ∧ critical*(√T)^3 ≤ d := by
  have hp := critical_pos
  let θ := min (min 1 ((ε/2)^2)) (η^2/critical)
  have hh : θ ≤ η^2/critical := min_le_right _ _
  refine ⟨θ, by unfold θ;positivity,min_le_of_left_le (min_le_left _ _),
    min_le_of_left_le (min_le_right _ _),?_⟩
  intro d T hd ht
  have he' : critical*(√T)^3 ≤ η^2*d :=
    (mul_le_mul_of_nonneg_left ht hp.le).trans (by
      rw [← mul_assoc,mul_comm critical];exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp hh) hd.le)
  exact ⟨he',he'.trans (mul_le_of_le_one_left hd.le (pow_le_one₀ hη.le hu))⟩

end Bulk.Marsh
