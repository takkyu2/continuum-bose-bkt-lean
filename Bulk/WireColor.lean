module

public import Bulk.WireRed

/-! # The conditional color is constant on the outputs at a vertex -/

@[expose] public section
noncomputable section

open Equiv Matrix
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {V : Type*} {v : ι → V} {w : Perm ι → ℝ} {P T R : Finset ι} {x : ι → ℝ}

/-- Unnormalized restriction to a specified set of occupied edges. -/
def law (w : Perm ι → ℝ) (P R : Finset ι) (π : Perm ι) :=
  if active π P = R then w π else 0

def mass (w : Perm ι → ℝ) (P R : Finset ι) := ∑ π, law w P R π

def color (w : Perm ι → ℝ) (P T R : Finset ι) (i : ι) :=
  ∑ π, law w P R π * ink π P T i

theorem UniformAt.zero_color (hw : UniformAt v w) (hx : Centered (split v R) x)
    (ht : T ⊆ P) :
    ∑ i, color w P T R i * x i = 0 := by
  classical
  let Q := P ∪ Rᶜ
  let u := Wire.restrict w P R
  have he : (∑ π, if Covered π Q then u π * ∑ p ∈ T, suffix π Q x (π p) else 0) = 0 := by
    have hs (p : ι) (hp : p ∈ T) :=
      (hw.restrict P R).one_arc hx (show p ∈ Q from Finset.mem_union_left _ (ht hp))
    have hz := Finset.sum_eq_zero hs
    rw [Finset.sum_comm] at hz
    refine Eq.trans (Finset.sum_congr rfl fun π _ => ?_) hz
    by_cases hc : Covered π Q
    · simp only [u,hc,↓reduceIte,Finset.mul_sum]
    · simp only [hc,↓reduceIte,Finset.sum_const_zero]
  change (∑ π, if Covered π (P ∪ Rᶜ) then Wire.restrict w P R π *
    ∑ p ∈ T, suffix π (P ∪ Rᶜ) x (π p) else 0) = 0 at he
  rw [restrict_sum w P R (fun π => ∑ p ∈ T, suffix π (P ∪ Rᶜ) x (π p))] at he
  simp only [color,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun π _ => ?_) he
  split_ifs with h
  · have hc : Covered π (P ∪ Rᶜ) := (active_eq_iff.mp h).2.2
    rw [← transport (g := ink π P T) hc (ht.trans Finset.subset_union_left)
      (by rw [← h];exact ink_widen π ht)]
    simp only [law,h,↓reduceIte,Finset.mul_sum,mul_assoc]
  · simp [law,h]

lemma centered_kick {a b : ι} (h : v a = v b) : Centered v (kick a b) := by
  intro g hg
  simp [kick,Pi.single_apply,mul_sub,Finset.sum_sub_distrib,hg a b h]

theorem UniformAt.color_eq (hw : UniformAt v w) (ht : T ⊆ P)
    {a b : ι} (ha : a ∈ R) (hb : b ∈ R) (h : v a = v b) :
    color w P T R a = color w P T R b := by
  have he := hw.zero_color (centered_kick (show split v R a = split v R b by
    simp [split,ha,hb,h])) ht
  simpa [kick,Pi.single_apply,mul_sub,Finset.sum_sub_distrib,sub_eq_zero] using he

lemma color_outside (w : Perm ι → ℝ) (ht : T ⊆ P) {i : ι} (hi : i ∉ R) :
    color w P T R i = 0 := by
  apply Finset.sum_eq_zero
  intro π _
  by_cases h : active π P = R
  · have he := ink_support π ht i (show i ∉ active π P by rwa [h])
    rw [he,mul_zero]
  · simp [law,h]

lemma law_nn (hn : ∀ π, 0 ≤ w π) (P R : Finset ι) (π : Perm ι) : 0 ≤ law w P R π := by
  unfold law
  split_ifs <;> simp [hn]

lemma color_bounds (hn : ∀ π, 0 ≤ w π) (P T R : Finset ι) (i : ι) :
    0 ≤ color w P T R i ∧ color w P T R i ≤ mass w P R :=
  ⟨Finset.sum_nonneg fun π _ => mul_nonneg (law_nn hn _ _ _) (ink_mem π P T i).1,
    Finset.sum_le_sum fun π _ => mul_le_of_le_one_right (law_nn hn _ _ _) (ink_mem π P T i).2⟩

end Bulk.Wire
