module

public import Mathlib

/-! # Contraction after conditioning on the sum of two independent reports -/

@[expose] public section
noncomputable section

open Finset
open scoped ComplexConjugate

namespace BoseGas2D.Gas.Phase

variable {X Y D : Type*} [Fintype X] [Fintype Y]

def Contracts (f : X → ℂ) (d : X → D) (q : ℝ) : Prop :=
  ∀ g : D → ℂ, (∀ s, ‖g s‖ = 1) → (∑ x, f x * g (d x)).re ≤ Fintype.card X * q

theorem polar (c : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ (c * z).re = ‖c‖ := by
  by_cases h : c = 0
  · exact ⟨1, by simp, by simp [h]⟩
  have hp := norm_pos_iff.mpr h
  refine ⟨conj c / (‖c‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hp.le, div_self hp.ne']
  · rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_div, Complex.ofReal_re, sq, mul_div_cancel_right₀ _ hp.ne']

theorem Contracts.bound {f : X → ℂ} {d : X → D} {q : ℝ} (hc : Contracts f d q)
    {B : ℝ} (hB : 0 ≤ B) (g : D → ℂ) (hg : ∀ s, ‖g s‖ ≤ B) :
    ‖∑ x, f x * g (d x)‖ ≤ Fintype.card X * q * B := by
  classical
  let K (s : D) := ∑ x with d x = s, f x
  have he (h : D → ℂ) : ∑ x, f x * h (d x) = ∑ s ∈ univ.image d, K s * h s := by
    rw [← sum_fiberwise_of_maps_to (fun i _ => mem_image_of_mem d (mem_univ i))
      (fun x => f x * h (d x))]
    exact sum_congr rfl fun s _ => by
      rw [show K s = ∑ x with d x = s, f x by rfl, sum_mul]
      exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  choose u hu hv using fun s => polar (K s)
  have h := hc u hu
  rw [he u, Complex.re_sum] at h
  simp_rw [hv] at h
  rw [he g]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h hB))
  rw [sum_mul]
  exact sum_le_sum fun s _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hg s) (norm_nonneg _)

theorem Contracts.product [Add D] {f : X → ℂ} {d : X → D} {q : ℝ}
    {g : Y → ℂ} {e : Y → D} {r : ℝ} (hf : Contracts f d q) (hg : Contracts g e r)
    (hr : 0 ≤ r) :
    Contracts (fun t : X × Y => f t.1 * g t.2) (fun t => d t.1 + e t.2) (q*r) := by
  intro u hu
  let H (b : D) := ∑ y, g y * u (b + e y)
  have hH (b : D) : ‖H b‖ ≤ Fintype.card Y * r := by
    simpa [H] using hg.bound zero_le_one (fun c => u (b+c)) (fun c => (hu _).le)
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp_rw [mul_assoc, ← mul_sum]
  exact (Complex.re_le_norm _).trans ((hf.bound (by positivity) H hH).trans_eq (by ring))

end BoseGas2D.Gas.Phase
