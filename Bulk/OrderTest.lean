module

public import Bulk.OrderFront
public import Bulk.OrderRead

/-! # Lipschitz estimates after inserting a stick and scaling the remaining pieces -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}

variable {u z : ℕ → ℝ}

lemma front_scale (hu : Profile u) (hz : Profile z) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    gap (front a u) (front a z) = (1-a) * gap u z := by
  have hs := (hu.front_valid ha).diff (hz.front_valid ha)
  unfold gap
  rw [hs.tsum_eq_zero_add]
  simp only [front,sub_self,abs_zero,zero_add,← mul_sub,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr ha.2),tsum_mul_left]

lemma front_change (hu : Profile u) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    gap (front a u) (front b u) ≤ 2 * |a-b| := by
  have hs := (hu.front_valid ha).diff (hu.front_valid hb)
  unfold gap
  rw [hs.tsum_eq_zero_add]
  simp only [front,← sub_mul,sub_sub_sub_cancel_left,abs_mul,abs_sub_comm b a,
    abs_of_nonneg (hu.nn _),tsum_mul_left]
  linarith [mul_le_of_le_one_right (abs_nonneg (a-b)) hu.mass]

def shrink (F : (ℕ → ℝ) → ℝ) (a : ℝ) (u : ℕ → ℝ) :=
  F (rank (front a u))

lemma Test.shrink {F : (ℕ → ℝ) → ℝ} (hF : Test F c) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    Test (PD.shrink F a) (c * (1-a)) := by
  refine ⟨mul_nonneg hF.rate (sub_nonneg.mpr ha.2),fun h => hF.value (h.front_valid ha).sorted,?_⟩
  intro u z hu hz
  rw [mul_assoc,← front_scale hu hz ha]
  exact (hF.lip (hu.front_valid ha).sorted (hz.front_valid ha).sorted).trans
    (mul_le_mul_of_nonneg_left (contraction (hu.front_valid ha) (hz.front_valid ha)) hF.rate)

lemma Test.slope (hF : Test F c) (hu : Profile u)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    |PD.shrink F a u - PD.shrink F b u| ≤ (2*c)*|a-b| := by
  refine (hF.lip (hu.front_valid ha).sorted (hu.front_valid hb).sorted).trans ?_
  rw [mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((contraction (hu.front_valid ha) (hu.front_valid hb)).trans (front_change hu ha hb)) hF.rate

lemma Test.diameter (hF : Test F c) (hu : Profile u) (hz : Profile z) :
    |F u - F z| ≤ 2*c :=
  (hF.lip hu hz).trans ((mul_le_mul_of_nonneg_left (gap_le hu hz) hF.rate).trans_eq (mul_comm _ _))

lemma zeros : Profile (fun _ : ℕ => (0:ℝ)) := ⟨fun _ => le_rfl,summable_zero,by simp⟩

end Bulk.PD
