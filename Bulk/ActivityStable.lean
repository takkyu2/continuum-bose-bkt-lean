module

public import Bulk.ActivityVary

/-! # Positivity under an integrated contact criterion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Activity

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas BoseGas2D.Gas.Expansion

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

variable {M : Net ι Ω} {f g : ι → Ω → ℝ} {i : ι} {U S : Finset ι} {q : ℝ} {W : ι → Ω → ℝ}

lemma Shield.perturb (h : Shield M q W) (ih : Before M q W U) (hf : Test f) :
    |M.R q f U - M.R q 1 U| ≤ (M.extra W q f U - 1)*M.R q 1 U := by
  let F := fun (S : Finset ι) j => if j ∈ S then f j else (1 : Ω → ℝ)
  have ht (S) : Test (F S) := by
    constructor
    · intro i;unfold F;split; exact hf.meas i; exact measurable_const
    · intro i x;unfold F;split; exact hf.nn i x;exact zero_le_one
    · intro i x;unfold F;split;exact hf.le i x;exact le_rfl
  have hex (S : Finset ι) (i : ι) (hi : i ∉ S) (hs : S ⊆ U) :
      M.extra W q (F S) (U.erase i) = M.extra W q f S := by
    unfold Net.extra
    refine congrArg Real.exp (congrArg (2/q * ·) ?_)
    have hsu := Finset.subset_erase.mpr ⟨hs,hi⟩
    rw [← Finset.sum_subset hsu (f := M.loss W (F S)) (fun j _ hj => ?_)]
    · exact Finset.sum_congr rfl fun j hj => by simp [Net.loss,F,hj]
    · simp [Net.loss,F,hj]
  have hv (S : Finset ι) (hs : S ⊆ U) :
      |M.R q (F S) U - M.R q 1 U| ≤ (M.extra W q f S - 1)*M.R q 1 U := by
    induction S using Finset.induction with
    | empty =>
      have he : F ∅ = 1 := funext fun j => by simp [F]
      simp [he,Net.extra]
    | insert i S hi ihS =>
      obtain ⟨hiU,hsu⟩ := Finset.insert_subset_iff.mp hs
      have hn := (ih _ (Finset.erase_ssubset hiU)).pos
      have hr := (h.ratio ih hiU).1
      have hq := h.pos
      have hh := h.site ih (ht S) (ht (insert i S)) hiU (by simp [F,hi])
        (fun j hj => by simp [F,Finset.ne_of_mem_erase hj])
      rw [hex S i hi hsu,show M.loss W (F (insert i S)) i = M.loss W f i by simp [Net.loss,F]] at hh
      have hv : M.R q 1 (U.erase i) ≤ 2/q * M.R q 1 U := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hq]
        linarith
      have hz := mul_pos (half_pos hq) hn
      have ha := (mul_le_mul_of_nonneg_right (h.step hi f) (hz.le.trans hr))
      have hb := (mul_le_mul_of_nonneg_left hv (mul_nonneg (h.loss_nn hf i) (M.extra_pos W q f S).le))
      refine (abs_sub_le _ (M.R q (F S) U) _).trans ?_
      linarith only [ha,hb,hh,ihS hsu]
  rw [← M.R_congr (q := q) (U := U) (f := F U) (g := f) (fun i hi => by simp [F,hi])]
  exact hv U (Finset.Subset.refl _)

theorem Shield.stable (h : Shield M q W) (U : Finset ι) : Stable M q W U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    refine ⟨?_,fun _ hi => (h.ratio ih hi).1,fun _ hi => (h.ratio ih hi).2,
      fun _ hf => h.perturb ih hf⟩
    rcases U.eq_empty_or_nonempty with he|⟨i,hi⟩
    · simp [he]
    exact lt_of_lt_of_le (mul_pos (half_pos h.pos) (ih _ (Finset.erase_ssubset hi)).pos)
      (h.ratio ih hi).1

end Bulk.Activity
