module

public import Gas.HighSquare
public import Gas.Bell

/-! # Averaging angular errors on a finite set of winding points -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Fourier

open MeasureTheory Finset
variable {ι : Type} [Fintype ι] (d : ι → Fin 2 → ℤ)

lemma average_bound {A Y E : ℝ} (hA : 0 < A)
    {f : ℝ × ℝ → ℝ} {g : (Fin 2 → ℤ) → ℝ}
    (h : ∀ w, Integrable (fun z => f z * Real.cos (mode w z)) square ∧
      (∫ z, f z * Real.cos (mode w z) ∂square) = area * g w)
    (hu : ∀ᵐ z ∂square, f z ≤ bell A z + E)
    (hd : Function.Injective d) (hl : ∀ i j, Y ≤ g (d i - d j)) :
    (Fintype.card ι:ℝ)^2 * (area*Y) ≤
      (Fintype.card ι:ℝ)^2 * (Real.pi/A) + E*(Fintype.card ι * area) := by
  obtain ⟨hi,he⟩ := peak_int d h
  obtain ⟨hq,hr⟩ := peak_area d hd
  let K := (Fintype.card ι:ℝ)^2
  have hm := integral_mono_ae hi (((int_bell hA).const_mul K).add (hq.const_mul E)) (by
    filter_upwards [hu] with z hz
    change f z * peak d z ≤ K * bell A z + E * peak d z
    refine (mul_le_mul_of_nonneg_right hz (peak_nn d z)).trans ?_
    rw [add_mul,mul_comm (bell _ _)]
    exact add_le_add (mul_le_mul_of_nonneg_right (peak_le d z) (Real.exp_pos _).le) le_rfl)
  change _ ≤ ∫ z, K * bell A z + E * peak d z ∂square at hm
  rw [he,integral_add ((int_bell hA).const_mul K) (hq.const_mul E),integral_const_mul,
    integral_const_mul,hr] at hm
  calc _ = ∑ _ : ι, ∑ _ : ι, area*Y := by simp [sq,mul_assoc]
    _ ≤ _ := (sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hl i j) area_pos.le).trans
      (hm.trans (add_le_add (mul_le_mul_of_nonneg_left (upper hA) (sq_nonneg _)) le_rfl))

end BoseGas2D.Gas.Fourier
