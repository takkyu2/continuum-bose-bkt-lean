module

public import Bulk.RibbonAll
public import Bulk.RibbonHeat
public import Bulk.TagTransfer
public import BoseGas2D.Gas.LoopGasSplit

/-! # Exact recovery of signed permutation statistics on the periodic heat grid -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

open scoped ENNReal NNReal Nat
open LoopBounds Limit
open BoseGas2D.Gas (links pairSum measurable_links measurable_pairSum)
open BoseGas2D.Gas.Tag (sector)

variable {v : Space → ℝ≥0∞} {L : ℝ} {n j : ℕ}

lemma raw_zero (hL : 0 < L) (j : ℕ) :
    raw L j 0 = legKernel (periodicHeat L (dt j)) (j:=j) := by
  rw [legKernel_eq_blockKernel hL (dt_pos _)]
  funext x y
  simp [raw,blockKernel_eq_arc]

lemma live_eq (hv : Measurable v) (hL : 0 < L) (m j : ℕ) (π : Perm (Fin n)) (X : Fin n → Leg j) :
    live (heatFlow hv hL m j) π X =
      vol (cellLegs L j) ^ Fintype.card (Fin n) *
        (links (legKernel (periodicHeat L (dt j))) π X *
          ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L (dt j) m) X))).toReal := by
  simp only [live,route,heatFlow,energy_empty,Pi.zero_apply,line,raw_zero hL,
    prod_mul_distrib,prod_const,card_univ,links,ENNReal.toReal_mul,ENNReal.toReal_prod,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,mul_assoc]

lemma grid_mass_eq (hv : Measurable v) (hL : 0 < L) (m j : ℕ) (π : Perm (Fin n)) :
    mass (heatFlow hv hL m j) π =
      Tag.weight L (gridKernel (Bulk.energy v L m) (1/1/(j+1)) j) π := by
  let H := legKernel (periodicHeat L (dt j)) (j:=j)
  let E := legEnergy v L (dt j) m (j:=j)
  let F := fun X => links H π X * ENNReal.ofReal (Real.exp (-pairSum E X))
  have hf : Measurable F := (measurable_links (measurable_legKernel
    (measurable_periodicHeat L (dt_pos j).le) j) π).mul
    ((measurable_pairSum (measurable_legEnergy hv _ _ _ _)).neg.exp.ennreal_ofReal)
  have hn (X : Fin n → Leg j) : F X < ⊤ := by
    refine (ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top).lt_top
    unfold links H
    rw [← raw_zero hL]
    exact ENNReal.prod_ne_top fun _ _ => raw_fin hL _ _ _
  have hh : mass (heatFlow hv hL m j) π = (sector (cellLegs L j) H E π).toReal := by
    rw [mass]
    simp_rw [live_eq]
    change (∫ X, vol (cellLegs L j) ^ Fintype.card (Fin n) * (F X).toReal
      ∂Measure.pi (fun _ : Fin n => normalize (cellLegs L j))) = _
    rw [integral_prod_vol _ (legs_pos hL _) (legs_fin hL _),
      integral_toReal hf.aemeasurable (.of_forall hn)]
    rfl
  have he := Tag.grid_sector hv hL one_pos m j π
  rw [hh]
  have he' : sector (cellLegs L j) H E π =
      ENNReal.ofReal (Tag.weight L (gridKernel (Bulk.energy v L m) (1/1/(j+1)) j) π) := by
    simpa [H,E,dt] using he
  rw [he',ENNReal.toReal_ofReal]
  exact Tag.weight_nonneg (isDominated_gridKernel hv L (by norm_num : (0:ℝ) < 1/1) m j) _

lemma bare_eq (hv : Measurable v) (hL : 0 < L) (m j : ℕ) (π : Perm (Fin n)) :
    bare (heatFlow hv hL m j) π =
      Tag.weight L (gridKernel (Bulk.energy 0 L m) (1/1/(j+1)) j) π := by
  have hz : Measurable (0 : Space → ℝ≥0∞) := measurable_const
  rw [← grid_mass_eq hz hL m j π]
  have he (X : Fin n → Leg j) : energy (legEnergy 0 L (dt j) m) ∅ X = 0 := by
    simp [energy_empty,pairSum,legEnergy,pairValue]
  -- The law and link are independent of the interaction. Expose just these
  -- projections before comparing the products and the integrals.
  have law_eq {w : Space → ℝ≥0∞} (hw : Measurable w) :
      (heatFlow hw hL m j).law = normalize (cellLegs L j) := rfl
  have link_eq {w : Space → ℝ≥0∞} (hw : Measurable w) :
      (heatFlow hw hL m j).link = line L j := rfl
  have energy_eq : (heatFlow hz hL m j).E = legEnergy 0 L (dt j) m := rfl
  simp only [bare,weight,mass,live,route,law_eq,link_eq,energy_eq,he,
    neg_zero,Real.exp_zero,mul_one]

end Bulk.Ribbon
