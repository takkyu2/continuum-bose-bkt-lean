module

public import Bulk.RibbonBudget
public import Bulk.RibbonMatch

/-! # The spatially binned inequality for one sector of permutations and marks -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon
open scoped NNReal
variable {S ι : Type} [MeasurableSpace S] [DecidableEq ι] (G : Flow S)
  [Fintype ι] {π : Perm ι} {k : ℕ} {A B P R T : Finset ι} {e a : ι × ι}
  {u : ℝ≥0} {c : ℝ} {X : ι → S}
  {M : List (ι × ι)} {W : Set (ι → S)}

open Half
variable {V : Type} [DecidableEq V] {m : ℕ} {f : ℝ → ℝ}

def sliceMass (W : Set (ι → S)) (π : Perm ι) := ∫ X in W, live G π X ∂joint ι G.law

lemma sliceMass_nn (W : Set (ι → S)) (π : Perm ι) : 0 ≤ sliceMass G W π :=
  integral_nonneg (live_nn _ _)

lemma gain_total (hc : 1 ≤ c) (hw : Fixed P W) (v : ι → V) (hm : 0 < m)
    (ha : A.card ≤ m) (hf : Probe f)
    (hn : ∀ i ∈ A, ∀ j ∈ A, v i = v j → ∀ X ∈ W, Near G k u c (X i) (X j)) (t : ℝ) :
    ∑ π ∈ sectionOf P k A, gain A v m f π * sliceMass G W π ≤
      16 * budget G P k A W u c t := by
  let H := fun (a : ι × ι) (π : Perm ι) => test A v m f π a.1 a.2
  let F := fun a => total G P k A W (contrast G a (H a))
  have he (i : ι) : F (i,i) = 0 := by
    simp only [F,total,contrast,turn,show swap i i = (1 : Perm ι) from swap_self _,mul_one,
      sub_self,zero_mul,integral_zero,sum_const_zero]
  obtain ⟨M,hp,hc',hu,hs⟩ := matching A v F he
  have hh (a : ι × ι) (h : a ∈ M) : ends a ⊆ A :=
    fun _ hi => hu ▸ used_mem.mpr ⟨a,h,hi⟩
  have hm' := matching_total G hc hw hu hp
    (fun a h => hn _ (ends_sub.mp (hh a h)).1 _ (ends_sub.mp (hh a h)).2 (hc' a h)) t H
    (fun a π => test_unit A v π hm ha hf _ _)
  have heq : ∑ π ∈ sectionOf P k A, gain A v m f π * sliceMass G W π =
      ∑ i ∈ A, ∑ j ∈ A, pick (colour A v) i j * F (i,j) := by
    simp only [gain,sum_mul,F,total,contrast,integral_const_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp only [H,turn,sliceMass,mul_assoc]
  rw [heq]
  change (M.map F).sum ≤ _ at hm'
  linarith only [hs,hm']

variable [Fintype V]

lemma sector_bound (hc : 1 ≤ c) (hw : Fixed P W) (v : ι → V) (hm : 0 < m)
    (ha : A.card ≤ m) (hf : Probe f) (hg : ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t))
    (hn : ∀ i ∈ A, ∀ j ∈ A, v i = v j → ∀ X ∈ W, Near G k u c (X i) (X j)) (t : ℝ) :
    (∑ π ∈ sectionOf P k A, panel f π A m * sliceMass G W π) ≤
      (m * primitive f (A.card/m) + ((Fintype.card V:ℝ)+1) + 16*t) * total G P k A W (live G) +
      (16 * Real.exp (-t) * c^m) * total G P k A W (free G u A) := by
  have h := sum_le_sum (s:=sectionOf P k A) (fun π _ => mul_le_mul_of_nonneg_right
    (reduction A v π hm ha hf hg) (sliceMass_nn G W π))
  conv_rhs at h =>
    rw [sum_congr rfl (g:=fun π => (m * primitive f (A.card/m) + ((Fintype.card V:ℝ)+1)) *
    sliceMass G W π + gain A v m f π * sliceMass G W π) (fun _ _ => add_mul _ _ _),
      sum_add_distrib,← mul_sum]
  have hw' := gain_total G hc hw v hm ha hf hn t
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc ha)
    (total_nn G P k A W (F:=free G u A) (fun _ _ => route_nn _ _ _ _ _))) (Real.exp_pos (-t)).le
  have ht : ∑ π ∈ sectionOf P k A, sliceMass G W π = total G P k A W (live G) := rfl
  rw [ht] at h
  unfold budget at hw'
  linarith only [h,hw',hh]

end Bulk.Ribbon
