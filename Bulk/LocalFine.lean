module

public import Bulk.LocalAverage
public import Bulk.LocalMesh

/-! # One allowance per fine bin controls arbitrary trial functions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal

open FieldBound
variable {L : ℝ} {n : ℕ} {f : (Fin n → Space) → ℝ}
variable {w : Space → ℝ≥0∞} {r ρ A : ℝ} {m : ℕ}

variable {k : ℕ} [NeZero k] {d C : ℝ}

theorem fine (u : Window w r) (hw : Measurable w) (he : ∀ x, w (-x) = w x)
    (ha : 0 < A) (hρ : 1 ≤ ρ) (hm : 1 ≤ m) (hL : 0 < L)
    (hd : 0 < d) (hd' : 2/d ≤ u.δ)
    (B : Finset (Fin 3 → ZMod k))
    (hc : ((mesh d L B).card:ℝ) * (A*ρ/u.η+1) ≤ C)
    (D : Set Space) (hD : ∀ x ∈ D, boxOf L k x ∈ B)
    (hf : IsTrial L (fun _ => D) f) (X : Fin n → Space) (hX : X ∈ cells (Fin n) L) :
    A * volume.real u.K * (n - C) * f X ^ 2 ≤
      ∫ z in u.U, spent (scaled w ρ) L A m X z * f X ^ 2 := by
  rw [integral_mul_const]
  by_cases h : ∀ i, X i ∈ D
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hc _)
      (mul_nonneg ha.le measureReal_nonneg)).trans ?_
    exact per_config u hw he ha hρ hm L X (mesh d L B) (fun i => part d L k (X i))
      (fun i => mem_mesh hd hL (hX i) (hD _ (h i)))
      (fun i j hij => (diam hd hL (hX i) (hX j) hij).trans_le hd')
  · push Not at h
    obtain ⟨i,hi⟩ := h
    rw [isTrial_eq_zero (i := i) hf hi]
    simp

theorem price (u : Window w r) (hw : Measurable w) (he : ∀ x, w (-x) = w x)
    (ha : 0 < A) (hr : A * r^2 ≤ 1) (hρ : 1 ≤ ρ) (hm : 1 ≤ m) (hL : 0 < L)
    (hd : 0 < d) (hd' : 2/d ≤ u.δ)
    (B : Finset (Fin 3 → ZMod k))
    (hc : ((mesh d L B).card:ℝ) * (A*ρ/u.η+1) ≤ C)
    (D : Set Space) (hD : ∀ x ∈ D, boxOf L k x ∈ B)
    (hf : IsTrial L (fun _ => D) f) :
    A/16 * (n - C) * (∫ X in cells (Fin n) L, f X ^ 2) ≤
      2⁻¹ * formEnergy L (energy (scaled w ρ) L m) f := by
  have hn := isNice_of_isTrial hf
  have hv : Measurable (scaled w ρ) := hw.const_mul _
  have h₁ := setIntegral_mono_on ((hn.sq.integrableOn hL).const_mul (A * volume.real u.K * (n-C)))
    (product u hv ha.le hn hL m).integral_prod_left (measurableSet_cells _)
    (fine u hw he ha hρ hm hL hd hd' B hc D hD hf)
  have h₂ := h₁.trans (averaged u hv ha.le hn hL m hr)
  rw [integral_const_mul] at h₂
  have h₃ : 0 ≤ formEnergy L (energy (scaled w ρ) L m) f := by
    unfold formEnergy
    exact integral_nonneg fun X => add_nonneg (gradSq_nonneg f X)
      (mul_nonneg (Limit.energy_nonneg _ _ _ X) (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (show 0 < volume.real u.K by linarith [u.mass,u.half])
  linarith only [h₂,mul_le_mul_of_nonneg_right u.half h₃]

end Bulk.Local
