module

public import Bulk.TurnMix
public import Bulk.TurnRelax

/-! # Joint measurability and comparison with the original flag test -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j : ℕ} {X : Par} {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j} {q H : ℝ}


variable [NeZero X.N] {W : Mix n j}
    (hv : Measurable X.v) (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (W G))

include hv hw

lemma measurable_cutFlags (V : Finset (Vertex X.N)) :
    Measurable fun u : (Fin n → Space) × (Fin n → Space) => cutFlags X W u.1 u.2 V := by
  refine Finset.measurable_fun_sum _ fun d _ => Finset.measurable_fun_sum _ fun S _ => ?_
  obtain ⟨hA,hB,hω,hy⟩ := measurable_data (j := j) d.2
  have hm : Measurable fun x : Data n j d.2 =>
      flagged X (W d.2) V x.1.1.1 x.1.1.2 d.1 d.2 S.1 S.2 x.1.2 x.2 :=
    Measurable.ite (measurableSet_subset_flag hv hA hB hy hω d.2 (S.1 ∪ S.2) V)
      (measurable_density_data hv (hw d.2) d.1 S.1 S.2) measurable_const
  exact (hm.lintegral_prod_right' (ν := volume)).lintegral_prod_right'

lemma cutFlags_le (h : Good X H j) {r q₁ : ℝ} (hr : X.r₀ ≤ r)
    (hq : 0 ≤ q) (hq₁ : 4*q ≤ q₁) (A B : Fin n → Space) (V : Finset (Vertex X.N)) :
    cutFlags X W A B V ≤ armsMean X.v X.L X.h X.m j A B fun P Q =>
      flagBound X.v X.N X.s X.h r (X.ν/2) X.α q₁ X.m X.K X.M₁ V P Q B := by
  have hn : 0 ≤ X.ν := by rw [h.area];norm_num
  refine le_trans (sum_mass_le h.toScales hv hn hq (.inl hq₁) hw A B V) ?_
  unfold armsMean Cut.pathInt
  exact lintegral_mono fun y => lintegral_mono fun P => mul_le_mul_right
    (lintegral_mono fun Q => mul_le_mul_right (relax_flags X hr V _ _ B q₁) _) _

end Bulk.Turn
