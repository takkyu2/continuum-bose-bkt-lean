module

public import Bulk.WireDual

/-! # Projection onto the classes of outputs on retained edges -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {V : Type*} {v : ι → V} {P R : Finset ι} {g : ι → ℝ} {φ : V → ℝ}

/-- The average on each group of edges with the same endpoint. -/
def Fits (v : ι → V) (R : Finset ι) (g : ι → ℝ) (φ : V → ℝ) :=
  ∀ h : V → ℝ, ∑ i ∈ R, h (v i) * (g i - φ (v i)) = 0

omit [Fintype ι] [DecidableEq ι] in
lemma exists_fit (v : ι → V) (R : Finset ι) (g : ι → ℝ) : ∃ φ, Fits v R g φ := by
  classical
  let D (y : V) := R.filter fun i => v i = y
  let φ := fun y => (∑ i ∈ D y, g i) / (D y).card
  refine ⟨φ,fun h => ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := R.image v) (g := v)
    (fun _ hi => Finset.mem_image_of_mem _ hi)]
  refine Finset.sum_eq_zero fun y hy => ?_
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hy
  have hd : (0:ℝ) < (D y).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩)
  refine (Finset.sum_congr (s₂ := D y)
    (g := fun j => h y * (g j - φ y)) rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]).trans ?_
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  simp [φ,mul_div_cancel₀ _ hd.ne']

variable {w : Perm ι → ℝ} {f : Perm ι → ι → ℝ}

lemma Fits.centered (h : Fits v R g φ) :
    Centered (split v R) (fun i => if i ∈ R then g i - φ (v i) else 0) := by
  classical
  intro F hF
  let h' (y) := if t : ∃ i ∈ R, v i = y then F t.choose else 0
  simp only [mul_ite,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  refine (Finset.sum_congr rfl ?_).trans (h h')
  intro i hi
  have he : ∃ j ∈ R, v j = v i := ⟨i,hi,rfl⟩
  have ee : F i = h' (v i) := by
    rw [show h' (v i) = F he.choose by simp [h',he]]
    exact hF _ _ (by simp [split,hi,he.choose_spec.1,he.choose_spec.2])
  rw [ee]

theorem UniformAt.fit_bound (hw : UniformAt v w) (hn : ∀ π, 0 ≤ w π)
    (hm : 0 < mass w P R) (hf : CycleTest f) (h : Fits v R (field w P R f) φ) :
    ∑ i ∈ R, (field w P R f i - φ (v i))^2 ≤ P.card := by
  let g := field w P R f
  let x := fun i => if i ∈ R then g i - φ (v i) else 0
  have hs : Supported R x := fun i hi => ite_eq_right hi
  have he : ∑ i, g i * x i = ∑ i, x i^2 := by
    have hl (i : ι) : g i * x i = x i^2 +
        if i ∈ R then φ (v i) * (g i - φ (v i)) else 0 := by
      unfold x
      split <;> ring
    simp_rw [hl]
    rw [Finset.sum_add_distrib,← Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.univ_inter,h φ,add_zero]
  have hi := hw.slice_dot hn hm hf h.centered hs
  change (∑ i, g i * x i)^2 ≤ _ * ∑ i, x i^2 at hi
  rw [he] at hi
  have eq : ∑ i, x i^2 = ∑ i ∈ R, (g i - φ (v i))^2 := by
    simp [x,ite_pow]
  rw [← eq]
  nlinarith [show (0:ℝ) ≤ P.card by positivity, Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => sq_nonneg (x i))]

end Bulk.Wire
