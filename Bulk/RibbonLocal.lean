module

public import Bulk.RibbonJensen
public import Bulk.RibbonScale
public import Bulk.CutLocal

/-! # An arbitrary sample reduces to bounded tests of pair exchanges in individual bins -/

@[expose] public section
noncomputable section
open Equiv Finset
namespace Bulk.Ribbon
open Half
variable {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  (A : Finset ι) (v : ι → V) (π : Perm ι) {f : ℝ → ℝ} {m : ℕ}

/-- The same test works for all permutations with the stated eligible set. -/
def test (A : Finset ι) (v : ι → V) (m : ℕ) (f : ℝ → ℝ) :=
  splitTest (shrink (A.card/m) f) (colour A v)

def gain (A : Finset ι) (v : ι → V) (m : ℕ) (f : ℝ → ℝ) (π : Perm ι) :=
  ∑ i ∈ A, ∑ j ∈ A, pick (colour A v) i j *
    (test A v m f π i j - test A v m f (π * swap i j) i j)

omit [Fintype V] in
lemma strip {i : ι} (hi : i ∈ A) (F : ι → ℝ) :
    (∑ j ∈ A, pick (colour A v) i j * F j) = ∑ j, pick (colour A v) i j * F j := by
  refine sum_subset (subset_univ _) fun j _ hj => ?_
  have h : colour A v i ≠ colour A v j := fun e => hj (separates A v hi e).1
  simp [pick,h]

omit [Fintype V] in
lemma test_unit (hm : 0 < m) (hA : A.card ≤ m) (hf : Probe f) (i j : ι) :
    0 ≤ test A v m f π i j ∧ test A v m f π i j ≤ 1 :=
  split_unit _ _ _ _ (shrink_probe hf
    ⟨by positivity,(div_le_one (by positivity)).mpr (Nat.cast_le.mpr hA)⟩)

omit [Fintype V] in
lemma local_ineq (hf : Probe f) :
    (∑ i ∈ A, f (localRatio (colour A v) π i)) ≤
      A.card * (∫ t in (0:ℝ)..1, f t) + (∑ i ∈ A, pick (colour A v) i i) +
        ∑ i ∈ A, ∑ j ∈ A, pick (colour A v) i j *
          (splitTest f (colour A v) π i j - splitTest f (colour A v) (π * swap i j) i j) := by
  have h (i : ι) (hi : i ∈ A) :
      f (localRatio (colour A v) π i) ≤
        (∫ t in (0:ℝ)..1, f t) + pick (colour A v) i i +
        ∑ j ∈ A, pick (colour A v) i j *
          (splitTest f (colour A v) π i j - splitTest f (colour A v) (π * swap i j) i j) := by
    rw [strip A v hi]
    simp only [mul_sub,sum_sub_distrib]
    linarith [one_probe (colour A v) π i hf]
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul] using (sum_le_sum h)

lemma reduction (hm : 0 < m) (hA : A.card ≤ m) (hf : Probe f)
    (hc : ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t)) :
    panel f π A m ≤ m * primitive f (A.card/m) + ((Fintype.card V:ℝ)+1) + gain A v m f π := by
  rcases A.eq_empty_or_nonempty with hA'|hA'
  · subst A
    simp [panel,primitive_zero,gain]
    positivity
  let a := (A.card:ℝ)/m
  have hp := card_pos.mpr hA'
  have ha : 0 < a := by unfold a; positivity
  have hu : a ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hA)
  have he : (A.card:ℝ) = m * a := (mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)).symm
  have ht : panel f π A m = panel (shrink a f) π A A.card := by
    unfold panel shrink share a
    refine sum_congr rfl fun i _ => congrArg f ?_
    rw [div_mul_eq_mul_div,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')]
  have hd := (sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (f:=fun i => pick (colour A v) i i) (fun i _ _ => pick_nn _ _ _)).trans (diag (colour A v))
  rw [Fintype.card_option,Nat.cast_add,Nat.cast_one] at hd
  rw [ht]
  refine (cvx_panel A v π hp (shrink_convex hc ha hu)).trans
    ((local_ineq A v π (shrink_probe hf ⟨ha.le,hu⟩)).trans ?_)
  have he' : (A.card:ℝ) * (∫ t in (0:ℝ)..1, shrink a f t) = m * primitive f a := by
    rw [he,mul_assoc,shrink_integral]
  rw [he']
  exact add_le_add (add_le_add le_rfl hd) le_rfl

end Bulk.Ribbon
