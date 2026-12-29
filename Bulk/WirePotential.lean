module

public import Bulk.WireSides
public import Bulk.WireProduct

/-! # Energy of the absorption potential and of arbitrary cycle observables -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {V : Type*} {v : ι → V} {P T R : Finset ι}
  {w : Perm ι → ℝ} {f : Perm ι → ι → ℝ} {σ : Perm ι}

def variation (v : ι → V) (σ : Perm ι) (R : Finset ι) (φ : V → ℝ) :=
  ∑ i ∈ R, (φ (v i) - φ (v (σ i))) ^ 2

def discrepancy (v : ι → V) (R : Finset ι) (g : ι → ℝ) (φ : V → ℝ) :=
  ∑ i ∈ R, (g i - φ (v i))^2

theorem UniformAt.cycle_energy (hw : UniformAt v w) (hn : ∀ π, 0 ≤ w π)
    (hm : 0 < mass w P R) (hf : CycleTest f) (hs : Fixed v w σ) :
    ∃ φ : V → ℝ, variation v σ R φ ≤ 4 * P.card ∧
      discrepancy v R (field w P R f) φ ≤ P.card := by
  obtain ⟨φ,ha,hb⟩ := hw.two_sides hn hm hf hs
  refine ⟨φ,?_,ha⟩
  let g := field w P R f
  have he (i : ι) : (φ (v i) - φ (v (σ i)))^2 ≤
      2 * (g i - φ (v i))^2 + 2 * (g i - φ (v (σ i)))^2 := by
    nlinarith [sq_nonneg (2*g i - φ (v i) - φ (v (σ i)))]
  refine le_trans (Finset.sum_le_sum fun i _ => he i) ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  unfold g
  linarith

lemma field_ink (w : Perm ι → ℝ) (P T R : Finset ι) (i : ι) :
    field w P R (fun π => ink π P T) i = color w P T R i / mass w P R :=
  avg_slice w P R _

lemma exists_potential (hw : UniformAt v w) (ht : T ⊆ P) (R : Finset ι) :
    ∃ φ : V → ℝ, ∀ i ∈ R, φ (v i) = color w P T R i := by
  classical
  let φ := fun y => if h : ∃ i ∈ R, v i = y then color w P T R h.choose else 0
  refine ⟨φ,fun i hi => ?_⟩
  have he : ∃ j ∈ R, v j = v i := ⟨i,hi,rfl⟩
  simp only [φ,dite_eq_left he]
  exact hw.color_eq ht he.choose_spec.1 hi he.choose_spec.2

theorem UniformAt.absorption (hw : UniformAt v w)
    (hm : 0 < mass w P R) (ht : T ⊆ P) (hs : Fixed v w σ) :
    ∃ φ : V → ℝ, variation v σ R φ + (∑ i ∈ P, φ (v i)^2) ≤ 9 * T.card ∧
      ∀ i ∈ R, φ (v i) = field w P R (fun π => ink π P T) i := by
  obtain ⟨τ,hwτ,htau⟩ := slice_witness hm
  obtain ⟨hp,hr,_⟩ := active_eq_iff.mp htau
  have he : Fixed v w τ := fun π hπ i => (hs π hπ i).trans (hs τ hwτ i).symm
  obtain ⟨g,hg⟩ := exists_potential hw ht R
  let φ := fun y => g y / mass w P R
  refine ⟨φ,?_,fun i hi => by rw [field_ink];simp only [φ,hg i hi]⟩
  have h1 := hw.energy he ht hr
  refine (mul_le_mul_iff_left₀ (pow_pos hm 2)).mp ?_
  rw [add_mul,variation,Finset.sum_mul,Finset.sum_mul]
  refine le_trans (add_le_add ?_ ?_) h1
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
      fun _ _ _ => sq_nonneg _)
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [φ,← hs τ hwτ i,hg i hi,hg (τ i) ((hr i).mpr hi),← sub_div,div_pow,
      div_mul_cancel₀ _ (pow_pos hm 2).ne',le_refl]
  · refine Finset.sum_le_sum fun i hi => ?_
    simp only [φ,hg i (hp hi),div_pow,div_mul_cancel₀ _ (pow_pos hm 2).ne',le_refl]

end Bulk.Wire
