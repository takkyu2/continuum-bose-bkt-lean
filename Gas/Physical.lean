module

public import BoseGas2D.Gas.GasLimitPartition
public import BoseGas2D.Gas.CutKernel
public import Gas.Disk
public import Gas.Scatter
import BoseGas2D.Gas.SlabLimit
import BoseGas2D.Gas.GalerkinKernel

/-!
# The heat kernel of the bounded disk gas

At height one the increasing potential truncations have already stabilized.
The kernel is an absolutely convergent Dyson expansion, strictly positive
on the covering plane. Its symmetric periodization is a Gram kernel.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Disk

open Cut Block

variable {ρ L t : ℝ} {n : ℕ}

theorem plane_eq (hρ : 1 ≤ ρ) (L : ℝ) (ht : 0 < t) (X Y : Fin n → Plane) :
    planeKernel (disk ρ) L t X Y = boundedKernel (energy (disk ρ) L 1) t X Y := by
  apply tendsto_nhds_unique (Limit.tendsto_boundedKernel (measurable_disk ρ) L ht X Y)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  rw [energy_stable hρ hm]

theorem dyson_sum (hρ : 1 ≤ ρ) (L : ℝ) (ht : 0 < t) (X Y : Fin n → Plane) :
    HasSum (fun k => dyson (energy (disk ρ) L 1) k t X Y) (planeKernel (disk ρ) L t X Y) ∧
    Summable (fun k => |dyson (energy (disk ρ) L 1) k t X Y|) ∧
    0 < planeKernel (disk ρ) L t X Y ∧ planeKernel (disk ρ) L t X Y ≤ freeKernel t X Y := by
  have h := (Limit.isDominated_planeKernel (measurable_disk ρ) L ht).le X Y
  rw [plane_eq hρ L ht] at h ⊢
  obtain ⟨B, hB⟩ := Limit.exists_energy_le (ι := Fin n) (disk ρ) L 1
  have hm := Limit.measurable_energy (ι := Fin n) (measurable_disk ρ) L 1
  have hs := Galerkin.hasSum_dyson hm hB ht X Y
  refine ⟨hs, hs.summable.abs, ?_, h⟩
  refine lt_of_lt_of_le ?_ (Slab.le_boundedKernel hm (Limit.energy_nonneg _ _ _) hB ht X Y)
  exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ => Trotter.heat_pos ht _)

theorem plane_symm (hρ : 1 ≤ ρ) (L : ℝ) (ht : 0 < t) (X Y : Fin n → Plane) :
    planeKernel (disk ρ) L t X Y = planeKernel (disk ρ) L t Y X := by
  obtain ⟨_, hB⟩ := Limit.exists_energy_le (ι := Fin n) (disk ρ) L 1
  rw [plane_eq hρ L ht, plane_eq hρ L ht]
  exact Galerkin.boundedKernel_comm (Limit.measurable_energy (measurable_disk ρ) L 1) hB ht X Y

def lifted (ρ L t : ℝ) (X Y : Fin n → Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (planeKernel (disk ρ) L t X Y)

def symHeat (ρ L t : ℝ) (X Y : Fin n → Plane) : ℝ≥0∞ :=
  mass (move L) (lifted ρ L t) X Y

theorem lifted_invariant (hρ : 1 ≤ ρ) (L : ℝ) (ht : 0 < t) :
    IsInvariantKernel (move (n := n) L) (lifted ρ L t) where
  measurable := (Limit.isDominated_planeKernel (measurable_disk ρ) L ht).measurable.ennreal_ofReal
  inv g X Y := by
    let e : (Fin n → Plane) ≃ᵐ (Fin n → Plane) :=
      { toFun := move L g
        invFun := move L g⁻¹
        left_inv := fun A => by rw [← move_mul, inv_mul_cancel, move_one]
        right_inv := fun A => by rw [← move_mul, mul_inv_cancel, move_one]
        measurable_toFun := measurable_move _ _
        measurable_invFun := measurable_move _ _ }
    rw [lifted, lifted, plane_eq hρ L ht, plane_eq hρ L ht]
    exact congrArg ENNReal.ofReal (Galerkin.boundedKernel_equiv e (measurePreserving_move L g)
      (fun a X Y => freeKernel_move L a g X Y) (energy_move (disk ρ) L 1 g) t X Y)

theorem lifted_join (hρ : 1 ≤ ρ) (L : ℝ) (ht : 0 < t) (X Y : Fin n → Plane) :
    lifted ρ L (2 * t) X Y = ∫⁻ Q, lifted ρ L t X Q * lifted ρ L t Q Y := by
  have hp := Limit.isDominated_planeKernel (ι := Fin n) (measurable_disk ρ) L ht
  have hi : Integrable (fun Q => planeKernel (disk ρ) L t X Q * planeKernel (disk ρ) L t Q Y) := by
    refine (Trotter.integrable_freeKernel_mul ht ht X Y).mono'
      ((hp.measurable.comp measurable_prodMk_left).mul
        (hp.measurable.comp measurable_prodMk_right)).aestronglyMeasurable ?_
    refine ae_of_all _ fun Q => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg _ _) (hp.nonneg _ _))]
    exact mul_le_mul (hp.le _ _) (hp.le _ _) (hp.nonneg _ _) ((hp.nonneg _ _).trans (hp.le _ _))
  have he : planeKernel (disk ρ) L (2 * t) X Y =
      ∫ Q, planeKernel (disk ρ) L t X Q * planeKernel (disk ρ) L t Q Y := by
    obtain ⟨_, hB⟩ := Limit.exists_energy_le (ι := Fin n) (disk ρ) L 1
    simp_rw [plane_eq hρ L ht, plane_eq hρ L (show 0 < 2 * t by positivity)]
    exact (Galerkin.integral_boundedKernel_mul
      (Limit.measurable_energy (measurable_disk ρ) L 1) hB ht X Y).symm
  rw [lifted, he, ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun Q => mul_nonneg (hp.nonneg _ _) (hp.nonneg _ _))]
  exact lintegral_congr fun Q => ENNReal.ofReal_mul (hp.nonneg X Q)

theorem measurable_symHeat (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) :
    Measurable (Function.uncurry (symHeat (n := n) ρ L t)) :=
  measurable_mass (isFold_move hL n) (lifted_invariant hρ L ht)

theorem symHeat_comm (hρ : 1 ≤ ρ) (L : ℝ) (ht : 0 < t) (X Y : Fin n → Plane) :
    symHeat ρ L t X Y = symHeat ρ L t Y X := by
  unfold symHeat mass
  rw [← (Equiv.inv (Move n)).tsum_eq fun g => lifted ρ L t Y (move L g X)]
  refine tsum_congr fun g => ?_
  have h := (lifted_invariant hρ L ht).inv g⁻¹ X (move L g Y)
  rw [← move_mul, inv_mul_cancel, move_one] at h
  rw [← h, lifted, plane_symm hρ L ht]
  rfl

theorem symHeat_gram (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (X Y : Fin n → Plane) :
    (n ! : ℝ≥0∞) * symHeat ρ L (2 * t) X Y =
      ∫⁻ Q, symHeat ρ L t X Q * symHeat ρ L t Y Q ∂Limit.cellVol L n := by
  have hk := lifted_invariant (n := n) hρ L ht
  refine (mass_chain (isFold_move hL n) hk hk (lifted_join hρ L ht) X Y).trans ?_
  exact lintegral_congr fun Q => congrArg (symHeat ρ L t X Q * ·) (symHeat_comm hρ L ht Q Y)

theorem symHeat_am (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (X Y : Fin n → Plane) :
    2 * symHeat ρ L t X Y ≤ symHeat ρ L t X X + symHeat ρ L t Y Y := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ t = 2 * s := ⟨t / 2, by positivity, by ring⟩
  have hF := isFold_move hL n
  have hm (X : Fin n → Plane) := IsInvariantKernel.measurable_right
    (measurable_symHeat hρ hL hs) X
  rw [← ENNReal.mul_le_mul_iff_right hF.ne_zero hF.ne_top, mul_left_comm, mul_add,
    symHeat_gram hρ hL hs, symHeat_gram hρ hL hs, symHeat_gram hρ hL hs]
  have hxx : Measurable fun Q => symHeat ρ L s X Q * symHeat ρ L s X Q := (hm X).mul (hm X)
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_add_left hxx]
  refine lintegral_mono fun Q => ?_
  rcases le_total (symHeat ρ L s X Q) (symHeat ρ L s Y Q) with h|h
  · obtain ⟨u, hu⟩ := exists_add_of_le h
    rw [hu]
    exact le_of_le_of_eq (le_add_of_nonneg_right (zero_le (a := u * u))) (by ring)
  · obtain ⟨u, hu⟩ := exists_add_of_le h
    rw [hu]
    exact le_of_le_of_eq (le_add_of_nonneg_right (zero_le (a := u * u))) (by ring)

end BoseGas2D.Gas.Disk
