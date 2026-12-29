module

public import Bulk.RotorLimit
public import Bulk.RotorEncode

/-! # Invariant information can be used in the cost itself -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift Batch
open scoped ENNReal

variable {X : Type} [MeasureSpace X] {R : X → X → Prop} {d s o : X → ℝ}
    {z : Space} {u n m : ℕ} {p q H A : ℝ} {F : X → ℝ → ℝ} {f g : ℝ → ℝ}
open Filter Topology

lemma enlarge (hz : Function.Injective (code z)) (hu : 1 ≤ u)
    (hd : Weight d) (hs : Measurable s) (ho : Measurable o) (hi : Still R o)
    (he : ∀ x, ∃ w, s x = o x + code z w)
    (h : ∀ f, Short z u f → ∀ g, Measurable g → Still R g →
      A ≤ ∫ x, d x * f (s x - g x))
    (hF : Family z u R d F) :
    A ≤ ∫ x, d x * F x (s x) := by
  obtain ⟨H,hH,hb⟩ := hF.cap
  obtain ⟨S,hS⟩ := exhaust
  choose f g hf hg hgi hcap ht using fun n => encode hz hu hF hH hb ho hi (S n) n
  have htend : Tendsto (fun n => ∫ x, d x * f n (s x - g n x)) atTop
      (𝓝 (∫ x, d x * F x (s x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => d x * (H+2))
      (fun n => (hd.meas.mul ((hf n).meas.comp (hs.sub (hg n)))).aestronglyMeasurable)
      (hd.int.mul_const _) ?_ ?_
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hd.nn _) ((hf n).nn _))]
      exact mul_le_mul_of_nonneg_left (hcap _ _) (hd.nn _)
    filter_upwards with x
    by_cases hd' : d x = 0
    · simp [hd']
    obtain ⟨w,hw⟩ := he x
    rw [hw]
    refine ((approx_tends (hF.nn x (o x + code z w))).const_mul (d x)).congr' ?_
    filter_upwards [hS w] with n hn
    exact congrArg (d x * ·) (ht n x hd' w hn).symm
  exact ge_of_tendsto htend (Eventually.of_forall fun n => h _ (hf n) _ (hg n) (hgi n))

end Bulk.Roll
