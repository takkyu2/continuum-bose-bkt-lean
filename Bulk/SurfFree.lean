module

public import Bulk.SurfLower
public import Bulk.WarmPressure
public import Bulk.RareArmsPi
public import Bulk.UnfoldGrid

/-! # Pointwise domination of every coefficient by the ideal gas -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset Kernel Limit
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

open LoopBounds

lemma free (L t : ℝ) (X Y : Fin n → Space) :
    planeKernel 0 L t X Y = freeKernel t X Y := by
  have hu (m : ℕ) (X : Fin n → Space) : energy 0 L m X = 0 := by
    simp [energy,pairValue]
  have hb (m : ℕ) : boundedKernel (energy 0 L m) t X Y = freeKernel t X Y := by
    rw [boundedKernel,tsum_eq_single 0]
    · rfl
    intro k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [dyson,hu]
  simp [planeKernel,hb]

theorem dominate (hv : IsRepulsive v) (hT : 0 < T) (L : ℝ) (n : ℕ) (c : ℝ≥0∞) :
    source v L T n c ≤ source 0 L T n c := by
  have ht := one_div_pos.mpr hT
  unfold source poly coeff
  refine sum_le_sum fun A _ => mul_le_mul_right (mul_le_mul_right (lintegral_mono fun X =>
    lintegral_mono fun Y => ?_) _) _
  unfold symHeat Block.mass
  refine ENNReal.tsum_le_tsum fun g => ENNReal.ofReal_le_ofReal ?_
  rw [free]
  exact (isDominated_planeKernel hv.measurable L ht).le _ _

lemma ideal_heat (hL : 0 < L) (ht : 0 < t) (X Y : Fin n → Space) :
    symHeat 0 L t X Y =
      ∑ π : Perm (Fin n), ∏ i, pheat L t (Y (π i) - X i) := by
  rw [← Half.heat_bose Warm.zero_legal hL ht]
  refine sum_congr rfl fun π _ => ?_
  rw [Half.heat_sum]
  simp only [lifted, free, Unfold.ofReal_freeKernel ht, Function.comp_apply, pheat]
  rw [ennreal_prod_tsum n (fun i u => ENNReal.ofReal (Bulk.heat t (Y (π i) - X i + period L u)))]
  refine tsum_congr fun u => prod_congr rfl fun i _ => ?_
  rw [add_sub_right_comm]

end Bulk.Surf
