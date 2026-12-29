module

public import Bulk.ActivityShield

/-! # One-site insertion when pair defects are small in the weighted mean -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Activity

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas BoseGas2D.Gas.Expansion

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- Induction data for the expansion on a given set. -/
structure Stable (M : Net ι Ω) (q : ℝ) (W : ι → Ω → ℝ) (U : Finset ι) : Prop where
  pos : 0 < M.R q 1 U
  lower : ∀ i ∈ U, q/2 * M.R q 1 (U.erase i) ≤ M.R q 1 U
  upper : ∀ i ∈ U, M.R q 1 U ≤ (3/2)*q * M.R q 1 (U.erase i)
  change : ∀ f, Test f → |M.R q f U - M.R q 1 U| ≤
    (M.extra W q f U - 1)*M.R q 1 U

variable {M : Net ι Ω} {f g : ι → Ω → ℝ} {i : ι} {U S : Finset ι} {q : ℝ} {W : ι → Ω → ℝ}

lemma Stable.abs (hs : Stable M q W U) (hf : Test f) :
    |M.R q f U| ≤ M.extra W q f U * M.R q 1 U := by
  have hh := abs_add_le (M.R q f U - M.R q 1 U) (M.R q 1 U)
  rw [sub_add_cancel,abs_of_pos hs.pos] at hh
  linarith [hs.change f hf]

def Before (M : Net ι Ω) (q : ℝ) (W : ι → Ω → ℝ) (U : Finset ι) : Prop :=
  ∀ S, S ⊂ U → Stable M q W S

lemma Shield.effect (h : Shield M q W) (hs : Stable M q W S) (i : ι) (hi : i ∉ S) :
    |M.R q 1 (insert i S) - q * M.R q 1 S| ≤ q/2 * M.R q 1 S := by
  have ha := (M.insertion q test_one hi).1
  have hb := (M.insertion q test_one hi).2
  simp only [Pi.one_apply,one_mul] at ha hb
  let R := M.R q 1 S
  have hg : ∀ᵐ x ∂M.μ i, |M.R q (M.add 1 i x) S - R| ≤ (W i x - 1)*R := by
    filter_upwards [h.extra_add test_one S i] with x he
    rw [M.extra_one,one_mul] at he
    exact (hs.change _ (test_one.add M i x)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub he (le_refl 1)) hs.pos.le)
  have hz : M.R q 1 (insert i S) - q * M.R q 1 S =
      ∫ x, M.R q (M.add 1 i x) S - R ∂M.μ i := by
    rw [integral_sub ha (integrable_const _),integral_const,probReal_univ,one_smul,hb]
    unfold R;ring
  have hm := (h.int i).sub (integrable_const (1:ℝ))
  rw [hz]
  refine (abs_integral_le_integral_abs).trans
    ((integral_mono_ae (ha.sub (integrable_const R)).abs (hm.mul_const R) hg).trans ?_)
  rw [integral_mul_const]
  simp only [Pi.sub_apply]
  rw [integral_sub (h.int i) (integrable_const _),integral_const,
    probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_right (by linarith [h.mean i]) hs.pos.le

lemma Shield.ratio (h : Shield M q W) (ih : Before M q W U)
    (hi : i ∈ U) : q/2 * M.R q 1 (U.erase i) ≤ M.R q 1 U ∧
      M.R q 1 U ≤ 3/2*q * M.R q 1 (U.erase i) := by
  have hh := h.effect (ih _ (Finset.erase_ssubset hi)) i (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hi,abs_le] at hh
  constructor <;> linarith

end Bulk.Activity
