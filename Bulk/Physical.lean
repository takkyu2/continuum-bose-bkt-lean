module

public import Bulk.GasLimitPartition
public import Bulk.CutKernel
public import Bulk.Height
public import Bulk.Scatter
import Bulk.SlabLimit
import Bulk.GalerkinKernel

/-!
# The heat kernel of the bounded finite-range gas

The height cutoff can be fixed before the kernels are evaluated.
The kernel is an absolutely convergent Dyson expansion, strictly positive
on the covering space. Its symmetric periodization is a Gram kernel.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal Nat

namespace Bulk.Kernel

open Cut Block

variable {v : Space → ℝ≥0∞} {L t : ℝ} {n : ℕ}

theorem plane_eq (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (X Y : Fin n → Space) :
    planeKernel v L t X Y = boundedKernel (energy v L (cutoff hv hL)) t X Y := by
  apply tendsto_nhds_unique (Limit.tendsto_boundedKernel hv.measurable L ht X Y)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (cutoff hv hL)] with m hm
  rw [stable hv hL hm]

theorem dyson_sum (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (X Y : Fin n → Space) :
    HasSum (fun k => dyson (energy v L (cutoff hv hL)) k t X Y) (planeKernel v L t X Y) ∧
    Summable (fun k => |dyson (energy v L (cutoff hv hL)) k t X Y|) ∧
    0 < planeKernel v L t X Y ∧ planeKernel v L t X Y ≤ freeKernel t X Y := by
  have h := (Limit.isDominated_planeKernel hv.measurable L ht).le X Y
  rw [plane_eq hv hL ht] at h ⊢
  obtain ⟨B, hB⟩ := Limit.exists_energy_le (ι := Fin n) v L (cutoff hv hL)
  have hm := Limit.measurable_energy (ι := Fin n) hv.measurable L (cutoff hv hL)
  have hs := Galerkin.hasSum_dyson hm hB ht X Y
  refine ⟨hs, hs.summable.abs, ?_, h⟩
  refine lt_of_lt_of_le ?_ (Slab.le_boundedKernel hm (Limit.energy_nonneg _ _ _) hB ht X Y)
  exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ => Trotter.heat_pos ht _)

theorem plane_symm (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (X Y : Fin n → Space) :
    planeKernel v L t X Y = planeKernel v L t Y X := by
  obtain ⟨_, hB⟩ := Limit.exists_energy_le (ι := Fin n) v L (cutoff hv hL)
  rw [plane_eq hv hL ht, plane_eq hv hL ht]
  exact Galerkin.boundedKernel_comm (Limit.measurable_energy hv.measurable L (cutoff hv hL)) hB ht X Y

def lifted (v : Space → ℝ≥0∞) (L t : ℝ) (X Y : Fin n → Space) : ℝ≥0∞ :=
  ENNReal.ofReal (planeKernel v L t X Y)

def symHeat (v : Space → ℝ≥0∞) (L t : ℝ) (X Y : Fin n → Space) : ℝ≥0∞ :=
  mass (move L) (lifted v L t) X Y

theorem lifted_invariant (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) :
    IsInvariantKernel (move (n := n) L) (lifted v L t) where
  measurable := (Limit.isDominated_planeKernel hv.measurable L ht).measurable.ennreal_ofReal
  inv g X Y := by
    let e : (Fin n → Space) ≃ᵐ (Fin n → Space) :=
      { toFun := move L g
        invFun := move L g⁻¹
        left_inv := fun A => by rw [← move_mul, inv_mul_cancel, move_one]
        right_inv := fun A => by rw [← move_mul, mul_inv_cancel, move_one]
        measurable_toFun := measurable_move _ _
        measurable_invFun := measurable_move _ _ }
    rw [lifted, lifted, plane_eq hv hL ht, plane_eq hv hL ht]
    exact congrArg ENNReal.ofReal (Galerkin.boundedKernel_equiv e (measurePreserving_move L g)
      (fun a X Y => freeKernel_move L a g X Y) (energy_move v L (cutoff hv hL) g) t X Y)

theorem lifted_join (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (X Y : Fin n → Space) :
    lifted v L (2 * t) X Y = ∫⁻ Q, lifted v L t X Q * lifted v L t Q Y := by
  have hp := Limit.isDominated_planeKernel (ι := Fin n) hv.measurable L ht
  have hi : Integrable (fun Q => planeKernel v L t X Q * planeKernel v L t Q Y) := by
    refine (Trotter.integrable_freeKernel_mul ht ht X Y).mono'
      ((hp.measurable.comp measurable_prodMk_left).mul
        (hp.measurable.comp measurable_prodMk_right)).aestronglyMeasurable ?_
    refine ae_of_all _ fun Q => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg _ _) (hp.nonneg _ _))]
    exact mul_le_mul (hp.le _ _) (hp.le _ _) (hp.nonneg _ _) ((hp.nonneg _ _).trans (hp.le _ _))
  have he : planeKernel v L (2 * t) X Y =
      ∫ Q, planeKernel v L t X Q * planeKernel v L t Q Y := by
    obtain ⟨_, hB⟩ := Limit.exists_energy_le (ι := Fin n) v L (cutoff hv hL)
    simp_rw [plane_eq hv hL ht, plane_eq hv hL (show 0 < 2 * t by positivity)]
    exact (Galerkin.integral_boundedKernel_mul
      (Limit.measurable_energy hv.measurable L (cutoff hv hL)) hB ht X Y).symm
  rw [lifted, he, ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun Q => mul_nonneg (hp.nonneg _ _) (hp.nonneg _ _))]
  exact lintegral_congr fun Q => ENNReal.ofReal_mul (hp.nonneg X Q)

theorem measurable_symHeat (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) :
    Measurable (Function.uncurry (symHeat (n := n) v L t)) :=
  measurable_mass (isFold_move hL n) (lifted_invariant hv hL ht)

theorem symHeat_comm (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (X Y : Fin n → Space) :
    symHeat v L t X Y = symHeat v L t Y X := by
  unfold symHeat mass
  rw [← (Equiv.inv (Move n)).tsum_eq fun g => lifted v L t Y (move L g X)]
  refine tsum_congr fun g => ?_
  have h := (lifted_invariant hv hL ht).inv g⁻¹ X (move L g Y)
  rw [← move_mul, inv_mul_cancel, move_one] at h
  rw [← h, lifted, plane_symm hv hL ht]
  rfl

theorem symHeat_gram (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (X Y : Fin n → Space) :
    (n ! : ℝ≥0∞) * symHeat v L (2 * t) X Y =
      ∫⁻ Q, symHeat v L t X Q * symHeat v L t Y Q ∂Limit.cellVol L n := by
  have hk := lifted_invariant (n := n) hv hL ht
  refine (mass_chain (isFold_move hL n) hk hk (lifted_join hv hL ht) X Y).trans ?_
  exact lintegral_congr fun Q => congrArg (symHeat v L t X Q * ·) (symHeat_comm hv hL ht Q Y)

theorem symHeat_am (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (X Y : Fin n → Space) :
    2 * symHeat v L t X Y ≤ symHeat v L t X X + symHeat v L t Y Y := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ t = 2 * s := ⟨t / 2, by positivity, by ring⟩
  have hF := isFold_move hL n
  have hm (X : Fin n → Space) := IsInvariantKernel.measurable_right
    (measurable_symHeat hv hL hs) X
  rw [← ENNReal.mul_le_mul_iff_right hF.ne_zero hF.ne_top, mul_left_comm, mul_add,
    symHeat_gram hv hL hs, symHeat_gram hv hL hs, symHeat_gram hv hL hs]
  have hxx : Measurable fun Q => symHeat v L s X Q * symHeat v L s X Q := (hm X).mul (hm X)
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_add_left hxx]
  refine lintegral_mono fun Q => ?_
  rcases le_total (symHeat v L s X Q) (symHeat v L s Y Q) with h|h
  · obtain ⟨u, hu⟩ := exists_add_of_le h
    rw [hu]
    exact le_of_le_of_eq (le_add_of_nonneg_right (zero_le (a := u * u))) (by ring)
  · obtain ⟨u, hu⟩ := exists_add_of_le h
    rw [hu]
    exact le_of_le_of_eq (le_add_of_nonneg_right (zero_le (a := u * u))) (by ring)

end Bulk.Kernel
