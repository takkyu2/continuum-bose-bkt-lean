module

public import Bulk.EstuaryLinear
public import Bulk.EstuarySector

/-! # A comparison between the old environment and the enlarged system -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Estuary
open MeasureTheory Metric Filter Topology
open _root_.Finset hiding dens
open scoped ENNReal Nat
open BoseGas2D.Gas (links pairSum links_permCongr pairSum_comp lintegral_comp_relabel lintegral_sum_type)
open Brook
open Shore (dens dens_meas)
variable {S : Type} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {M : S → S → ℝ≥0∞} {E : S → S → ℝ} {F : S → ℝ≥0∞}
    {n j k m i p r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {K H U V : ℝ≥0∞}

lemma contribution_meas [NeZero k] (hM : Measurable (Function.uncurry M))
    (hE : Measurable (Function.uncurry E)) (hF : Measurable F) (n : ℕ) :
    Measurable (contribution ν M E F (n:=n) k) := by
  unfold contribution
  refine Measurable.lintegral_prod_right' (f:=fun w : (Fin n → S) × (Fin k → S) =>
    links M (finRotate k) w.2 * extra E w.1 w.2 * F (w.2 0)) ?_
  refine Measurable.mul (Measurable.mul
    ((BoseGas2D.Gas.measurable_links hM _).comp measurable_snd) ?_) (hF.comp (by fun_prop))
  refine Measurable.ennreal_ofReal (Measurable.exp (Measurable.neg (Measurable.add
    ((BoseGas2D.Gas.measurable_pairSum hE).comp measurable_snd) ?_)))
  exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
    hE.comp (f:=fun w : (Fin n → S) × (Fin k → S) => (w.2 a,w.1 b)) (by fun_prop)

lemma compare [NeZero k] (hM : Measurable (Function.uncurry M))
    (hE : Measurable (Function.uncurry E)) (hs : ∀ x y, E x y = E y x)
    (hF : Measurable F) {X : (Fin n → S) → ℝ≥0∞} (hX : Measurable X)
    (h : ∀ Y, U ≤ K*X Y + V*contribution ν M E F k Y) :
    U * sumMass ν M E n (fun _ => 1) ≤
      K * sumMass ν M E n X + V * sumMass ν M E (n+k) (count F) := by
  have he := sum_linear (ν:=ν) hM hE measurable_const hX (contribution_meas (ν:=ν) (k:=k) hM hE hF n)
    (fun Y => le_trans (mul_one U).le (h Y))
  exact he.trans (add_le_add le_rfl (mul_le_mul_right (submass hM hE hs hF n) _))

end Bulk.Estuary
