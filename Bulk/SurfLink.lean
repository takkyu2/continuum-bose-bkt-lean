module

public import Bulk.SurfFree

/-! # The constant-orbital source adds one constant to each free link -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset Kernel Limit
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

open LoopBounds BoseGas2D.Gas

def link (L t : ℝ) (c : ℝ≥0∞) (x y : Space) := c*(V L)⁻¹ + pheat L t (y-x)

lemma link_meas (L t : ℝ) (c : ℝ≥0∞) : Measurable (Function.uncurry (link L t c)) :=
  measurable_const.add ((measurable_pheat _ _).comp (measurable_snd.sub measurable_fst))

lemma expansion (f : Fin n → ℝ≥0∞) (c u : ℝ≥0∞) :
    poly c univ (fun A => ∏ i, if i ∈ A then u else f i) = ∏ i, (c*u + f i) := by
  rw [poly,Finset.prod_add]
  refine sum_congr rfl fun A _ => ?_
  rw [← prod_sdiff (subset_univ A) (f:=fun i => if i ∈ A then u else f i)]
  have hl : (∏ i ∈ univ \ A, if i ∈ A then u else f i) = ∏ i ∈ univ \ A, f i :=
    prod_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2
  have hr : (∏ i ∈ A, if i ∈ A then u else f i) = ∏ _ ∈ A, u :=
    prod_congr rfl fun i hi => if_pos hi
  rw [hl,hr,prod_const,prod_const,mul_pow]
  ring

def openLink (L t : ℝ) (π : Perm (Fin n)) (X Y : Fin n → Space) :=
  ∏ i, pheat L t (Y i - X (π.symm i))

lemma link_integral (hL : 0 < L) (ht : 0 < t) (π : Perm (Fin n))
    (X : Fin n → Space) (A : Finset (Fin n)) :
    ∫⁻ Y, openLink L t π X (mix A X Y) ∂law (flat L) (Fin n) =
      ∏ i, if i ∈ A then (V L)⁻¹ else pheat L t (X i - X (π.symm i)) := by
  letI := flat_prob hL
  let f := fun (i : Fin n) (x : Space) => pheat L t ((if i ∈ A then x else X i) - X (π.symm i))
  have hm (i : Fin n) : Measurable (f i) := by
    unfold f
    by_cases h : i ∈ A
    · simp only [h,↓reduceIte]
      exact (measurable_pheat _ _).comp (measurable_id.sub measurable_const)
    · simp only [h,↓reduceIte]
      exact measurable_const
  refine (RareArms.lintegral_prod_confM (ν:=flat L) hm).trans (prod_congr rfl fun i _ => ?_)
  by_cases h : i ∈ A
  · simp only [f,h,↓reduceIte]
    rw [flat,lintegral_smul_measure,smul_eq_mul,Half.box,lintegral_cell_pheat hL ht,mul_one]
  · simp [f,h]

lemma link_source (hL : 0 < L) (ht : 0 < t) (π : Perm (Fin n))
    (X : Fin n → Space) (c : ℝ≥0∞) :
    poly c univ (fun A => ∫⁻ Y, openLink L t π X (mix A X Y) ∂law (flat L) (Fin n)) =
      links (link L t c) π X := by
  simp_rw [link_integral hL ht]
  rw [expansion (fun i => pheat L t (X i-X (π.symm i))),← Equiv.prod_comp π]
  simp [links,link]

end Bulk.Surf
