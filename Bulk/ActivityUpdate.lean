module

public import BoseGas2D.Gas.Expansion

/-! # Resampling one point of a product probability measure -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Activity

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas BoseGas2D.Gas.Expansion

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

lemma update_map (P : ι → Measure Ω) [∀ j, IsProbabilityMeasure (P j)] (i : ι) :
    Measure.map (fun t : Ω × (ι → Ω) => Function.update t.2 i t.1)
      ((P i).prod (Measure.pi P)) = Measure.pi P := by
  symm
  refine Measure.pi_eq fun S hS => ?_
  let T := Function.update S i univ
  have he : (fun t : Ω × (ι → Ω) => Function.update t.2 i t.1) ⁻¹' univ.pi S =
      S i ×ˢ univ.pi T := by
    ext t
    simp only [mem_preimage,mem_univ_pi,mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases hj : j = i
      · simp [T,hj]
      · simpa [T,hj] using h j
    · rintro ⟨h1,h2⟩ j
      by_cases hj : j = i
      · simp [hj,h1]
      · simpa [T,hj] using h2 j
  have hm : Measurable (fun t : Ω × (ι → Ω) => Function.update t.2 i t.1) := by fun_prop
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS),he,Measure.prod_prod,Measure.pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),← Finset.mul_prod_erase _ (fun j => P j (S j))
      (Finset.mem_univ i),show T i = univ from Function.update_self _ _ _,measure_univ,one_mul]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => by simp [T,Finset.ne_of_mem_erase hj])

lemma update_integral (P : ι → Measure Ω) [∀ j, IsProbabilityMeasure (P j)] (i : ι)
    {F : (ι → Ω) → ℝ} (h : Measurable F) (hi : Integrable F (Measure.pi P)) :
    Integrable (fun x => ∫ y, F (Function.update y i x) ∂Measure.pi P) (P i) ∧
    (∫ y, F y ∂Measure.pi P) = ∫ x, ∫ y, F (Function.update y i x) ∂Measure.pi P ∂P i := by
  let g := fun t : Ω × (ι → Ω) => Function.update t.2 i t.1
  have hm : Measurable g := by dsimp [g]; fun_prop
  have hg : Integrable (fun t => F (g t)) ((P i).prod (Measure.pi P)) := by
    apply Integrable.comp_measurable _ hm
    rw [show Measure.map g ((P i).prod (Measure.pi P)) = Measure.pi P from update_map P i]
    exact hi
  refine ⟨hg.integral_prod_left,?_⟩
  rw [← integral_prod _ hg]
  symm
  exact (integral_map hm.aemeasurable h.aestronglyMeasurable).symm.trans
    (by rw [show Measure.map g ((P i).prod (Measure.pi P)) = Measure.pi P from update_map P i])

end Bulk.Activity
