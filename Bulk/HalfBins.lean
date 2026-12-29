module

public import Bulk.HalfSectors
public import Bulk.HalfTorus

/-! # Measurable bins of small diameter, including the last truncated bin -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Bulk.Half

variable {h L : ℝ}

abbrev Palette (L h : ℝ) := Fin 3 → Fin ⌈L/h⌉₊

def bins (L h : ℝ) (a : Palette L h) : Set Space :=
  {x | x ∈ cell L ∧ ∀ i, ⌊x i / h⌋₊ = (a i).val}

lemma bins_part (hh : 0 < h) (L : ℝ) : Partition (box L) (bins L h) where
  meas a := by
    change MeasurableSet (cell L ∩ {x : Space | ∀ i, ⌊x i / h⌋₊ = (a i).val})
    refine (Unfold.measurableSet_cell L).inter ?_
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    exact measurableSet_eq_fun (Nat.measurable_floor.comp (by fun_prop : Measurable fun x : Space => x i / h))
      measurable_const
  law := by
    refine ⟨cell L,Unfold.measurableSet_cell L,?_,fun x hx => ?_⟩
    · rw [box,Measure.restrict_restrict (Unfold.measurableSet_cell L),Set.inter_self]
    have hi (i : Fin 3) : ⌊x i / h⌋₊ < ⌈L/h⌉₊ :=
      (Nat.floor_lt (div_nonneg (hx i).1 hh.le)).mpr
        ((div_lt_div_of_pos_right (hx i).2 hh).trans_le (Nat.le_ceil _))
    refine ⟨fun i => ⟨_,hi i⟩,⟨hx,fun _ => rfl⟩,fun a ha => ?_⟩
    exact funext fun i => Fin.ext (ha.2 i).symm

lemma bins_diff (hh : 0 < h) (a : Palette L h) {x y : Space}
    (hx : x ∈ bins L h a) (hy : y ∈ bins L h a) (i : Fin 3) :
    x i - y i ≤ h := by
  have h₁ := Nat.lt_floor_add_one (x i / h)
  have h₂ := Nat.floor_le (div_nonneg (hy.1 i).1 hh.le)
  rw [hx.2 i] at h₁
  rw [hy.2 i] at h₂
  have ht : (x i - y i)/h ≤ 1 := by rw [sub_div]; linarith
  simpa using (div_le_iff₀ hh).mp ht

lemma bins_small (hh : 0 < h) (a : Palette L h) (x : Space) (hx : x ∈ bins L h a)
    (y : Space) (hy : y ∈ bins L h a) : ‖x-y‖ ≤ 2*h := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum (g:=fun _ => h^2) fun i _ => ?_).trans ?_
  · simp only [PiLp.sub_apply,Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨?_,bins_diff hh a hx hy i⟩) _
    linarith [bins_diff hh a hy hx i]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  nlinarith [sq_nonneg h]

lemma bins_count (hh : 0 < h) (hL : 0 < L) :
    (Fintype.card (Palette L h) : ℝ) ≤ (L/h + 1)^3 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (Nat.ceil_lt_add_one (div_pos hL hh).le).le _

end Bulk.Half
