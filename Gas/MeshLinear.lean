module

public import Gas.Expense

/-! # Positive linearity and exchangeability of the two-time law -/

@[expose] public section
noncomputable section

open MeasureTheory Equiv Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Seam.Mesh
open Cut

variable (t : Mesh) {n : ℕ}

abbrev Charge (n : ℕ) := Perm (Fin n) → (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞

theorem mono {H G : Charge n} (h : ∀ π A Y, H π A Y ≤ G π A Y) :
    t.total n H ≤ t.total n G :=
  mul_le_mul_right (sum_le_sum fun π _ => tsum_le_tsum fun _ => lintegral_mono fun A =>
    lintegral_mono fun Y => mul_le_mul_right (h π A Y) _) _

theorem scale (H : Charge n) (c : ℝ) :
    t.total n (fun π A Y => ENNReal.ofReal c * H π A Y) =
      ENNReal.ofReal c * t.total n H := by
  simp only [total,t.raw_mul _ _ ENNReal.ofReal_ne_top,← mul_sum]
  rw [mul_left_comm]

theorem add (H G : Charge n) (hm : ∀ π, Measurable (Function.uncurry (H π))) :
    t.total n (fun π A Y => H π A Y + G π A Y) = t.total n H + t.total n G := by
  unfold total
  rw [← mul_add,← sum_add_distrib]
  refine congrArg (_ * ·) (sum_congr rfl fun π _ => ?_)
  unfold raw
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun b => ?_
  have hf : Measurable (fun p : (Fin n → Plane) × (Fin n → Plane) =>
      t.density π b p.1 p.2 * H π p.1 p.2) := (t.density_meas π b).mul (hm π)
  have hh : Measurable fun A => ∫⁻ Y, t.density π b A Y * H π A Y := hf.lintegral_prod_right'
  rw [← lintegral_add_left hh]
  refine lintegral_congr fun A => ?_
  have he : Measurable fun Y => t.density π b A Y * H π A Y := hf.comp measurable_prodMk_left
  simp_rw [mul_add,lintegral_add_left he]

theorem sum_total {S : Type} [Fintype S] (H : S → Charge n)
    (hm : ∀ i π, Measurable (Function.uncurry (H i π))) :
    t.total n (fun π A Y => ∑ i, H i π A Y) = ∑ i, t.total n (H i) := by
  unfold total
  rw [← mul_sum,sum_comm (f := fun i π => t.raw π (H i π))]
  refine congrArg (_ * ·) (sum_congr rfl fun π _ => ?_)
  unfold raw
  conv_rhs => rw [← tsum_fintype (L := .unconditional _), ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  have hf (i : S) : Measurable (fun p : (Fin n → Plane) × (Fin n → Plane) =>
      t.density π b p.1 p.2 * H i π p.1 p.2) := (t.density_meas π b).mul (hm i π)
  have hh (i : S) : Measurable fun A => ∫⁻ Y, t.density π b A Y * H i π A Y :=
    (hf i).lintegral_prod_right'
  rw [tsum_fintype,← lintegral_finsetSum _ fun i _ => hh i]
  refine lintegral_congr fun A => ?_
  have he (i : S) : Measurable fun Y => t.density π b A Y * H i π A Y :=
    (hf i).comp measurable_prodMk_left
  simp only [mul_sum,lintegral_finsetSum _ fun i _ => he i]

def byLabel (d : ℕ) (i : Fin n) : Charge n :=
  fun π _ _ => ENNReal.ofReal (capped d (orbit π i).card)

def truncated (d n : ℕ) :=
  Tag.z t.v t.L t.T t.m t.j (n := n+1) (fun π => capped d (orbit π 0).card)

theorem everyone (d n : ℕ) :
    t.total (n+1) (fun π A Y => ∑ i, byLabel d i π A Y) =
      ((n+1 : ℕ) : ℝ≥0∞) * t.truncated d n := by
  have he (i : Fin (n+1)) : t.total (n+1) (byLabel d i) = t.truncated d n := by
    unfold byLabel truncated
    rw [t.total_const]
    simpa only [Equiv.swap_apply_left] using Tag.z_label (v := t.v) t.L t.T t.m t.j
      (swap 0 i) (capped d) 0
  rw [t.sum_total (byLabel d) (fun _ _ => measurable_const)]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end BoseGas2D.Gas.Seam.Mesh
