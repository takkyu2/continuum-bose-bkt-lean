module

public import Bulk.HearthPeak

/-! # Measurable sums over moving sets without counting repeated points -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Hearth
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
open Gate (start)
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
variable {X Y : Fin n → Space} {Z : Paths (Yard.spare σ k G).card j}
open Yard
variable {V₁ V₂ : Finset Space} {ξ : ℝ} {O : Finset (Fin n)}


lemma image_sum (F : Paths n j → Fin n → Space) (hf : ∀ i, Measurable fun P => F P i)
    (f : Paths n j → Space → ℝ≥0∞) (hm : ∀ i, Measurable fun P => f P (F P i))
    (I : Finset (Fin n)) :
    Measurable fun P => ∑ p ∈ I.image (F P), f P p := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I _ ih =>
    have he : MeasurableSet {P | F P i ∈ I.image (F P)} := by
      simp only [mem_image,Set.ofPred_exists,Set.ofPred_and]
      exact MeasurableSet.iUnion fun w =>
        (Quay.constant _).inter (measurableSet_eq_fun (hf w) (hf i))
    have hm' : Measurable (fun P => if F P i ∈ I.image (F P) then
        ∑ p ∈ I.image (F P), f P p else f P (F P i) + ∑ p ∈ I.image (F P), f P p) :=
      Measurable.ite he ih ((hm i).add ih)
    convert hm' using 1
    funext P
    rw [image_insert]
    by_cases hp : F P i ∈ I.image (F P)
    · simp [hp]
    simp [hp]

lemma wall_sum (L r t : ℝ) (I : Finset (Fin n))
    {F : Paths n j → Fin n → Space} (hf : ∀ i, Measurable fun P => F P i)
    {x z : Paths n j → Space} (hx : Measurable x) (hz : Measurable z) :
    Measurable (fun P => ∑ p ∈ Kiln.wall L r (I.image (F P)) (x P), hop L t (z P) p) := by
  simp only [Kiln.wall,sum_filter]
  apply image_sum F hf
  intro i
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  rw [Set.ofPred_and]
  exact (measurableSet_eq_fun (hf i) hx).compl.inter
    (measurableSet_le (Quay.distance (hf i) hx L) measurable_const)

end Bulk.Hearth
