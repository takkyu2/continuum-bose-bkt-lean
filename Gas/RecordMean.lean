module

public import Gas.Observation

/-! # A union bound for the joint canonical distribution of labels and lifts -/

@[expose] public section
noncomputable section

open MeasureTheory Equiv Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Record

open Limit Disk

variable {ρ L T : ℝ} {n : ℕ} {F G : Obs n}

def Valid (ρ L T : ℝ) (F : Obs n) := ∀ π,
  Summable fun u => F π u * liftTrace ρ L T π u

lemma UnitBound.valid (h : UnitBound F) (ρ : ℝ) (hL : 0 < L) (hT : 0 < T) : Valid ρ L T F := by
  intro π
  have ht := one_div_pos.mpr hT
  have := isFiniteMeasure_cellVol hL n
  exact (isFrame_closed hL n π).summable_weight
    (isDominated_planeKernel (measurable_disk ρ) L ht) hL ht (h.allowed π)

lemma Valid.add (hf : Valid ρ L T F) (hg : Valid ρ L T G) : Valid ρ L T (F+G) := by
  intro π
  exact ((hf π).add (hg π)).congr fun _ => (add_mul ..).symm

lemma linear (hf : Valid ρ L T F) (hg : Valid ρ L T G) :
    boseMean ρ L T n (F+G) = boseMean ρ L T n F + boseMean ρ L T n G := by
  unfold boseMean
  simp only [Pi.add_apply,add_mul,Summable.tsum_add (hf _) (hg _),Finset.sum_add_distrib,
    mul_add,add_div]

lemma monotone (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T)
    (hf : Valid ρ L T F) (hg : Valid ρ L T G) (h : F ≤ G) :
    boseMean ρ L T n F ≤ boseMean ρ L T n G := by
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_)
      (by positivity)) (partition_pos hρ hL hT n).le
  intro π _
  exact (hf π).tsum_le_tsum (fun u => mul_le_mul_of_nonneg_right (h π u)
    (Turn.pos ρ L hT π u)) (hg π)

def rot (F : Obs n) : Obs n := fun π u => F π (Turn.lifts n u)

lemma UnitBound.rotated (h : UnitBound F) : UnitBound (rot F) := fun π u => h π (Turn.lifts n u)

lemma symmetry (ρ L T : ℝ) (F : Obs n) :
    boseMean ρ L T n (rot F) = boseMean ρ L T n F := by
  unfold boseMean
  congr 2
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← (Turn.lifts n).tsum_eq (fun u => F π u * liftTrace ρ L T π u)]
  exact tsum_congr fun u => congrArg (F π (Turn.lifts n u) * ·) (Turn.weight ρ L (1/T) π u).symm

lemma cover {H : Obs n} (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T)
    (hf : UnitBound F) (hg : UnitBound G) (hh : UnitBound H)
    (hall : ∀ π u, 1 ≤ F π u + G π u + H π u + rot H π u) :
    1 ≤ boseMean ρ L T n F + boseMean ρ L T n G + 2*boseMean ρ L T n H := by
  have hf' := hf.valid ρ hL hT
  have hg' := hg.valid ρ hL hT
  have hh' := hh.valid ρ hL hT
  have hr := hh.rotated.valid ρ hL hT
  have h1 : UnitBound (fun (_ : Perm (Fin n)) _ => 1) := fun _ _ => ⟨zero_le_one,le_rfl⟩
  have h := monotone hρ hL hT (h1.valid ρ hL hT) (((hf'.add hg').add hh').add hr) hall
  rw [linear ((hf'.add hg').add hh') hr,linear (hf'.add hg') hh',linear hf' hg',
    symmetry,Tag.mean_const hρ hL hT] at h
  linarith

end BoseGas2D.Gas.Record
