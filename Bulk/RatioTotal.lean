module

public import Bulk.RatioMark

/-! # Integration of statistics of the fixed points and the insertion mass -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.AddOne

open MeasureTheory Finset BoseGas2D.Gas
open scoped ENNReal Nat
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {M : S → S → ℝ≥0∞} {E : S → S → ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
abbrev Stat := ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞

def slice (ν : Measure S) (M : S → S → ℝ≥0∞) (E : S → S → ℝ) (f : Stat) (π : Perm ι) :=
  ∫⁻ v, base M E π v * f (count π) (budget ν M E v) ∂Measure.pi fun _ => ν

def total (ν : Measure S) (M : S → S → ℝ≥0∞) (E : S → S → ℝ) (n : ℕ) (f : Stat) : ℝ≥0∞ :=
  (n ! : ℝ≥0∞)⁻¹ * ∑ π : Perm (Fin n), slice ν M E f π

lemma slice_map (e : ι ≃ κ) (f : Stat) (π : Perm ι) :
    slice ν M E f (e.permCongr π) = slice ν M E f π := by
  rw [slice,slice,← lintegral_comp_relabel e]
  refine lintegral_congr fun v => ?_
  rw [base_map,budget_map,count_map]

def solo (ν : Measure S) (M : S → S → ℝ≥0∞) (E : S → S → ℝ) (f : Stat)
    (ι : Type) [Fintype ι] [DecidableEq ι] (i : ι) (π : Perm ι) :=
  if π i = i then slice ν M E f π else 0

lemma solo_map (f : Stat) (ι κ : Type) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (i : ι) (π : Perm ι) :
    solo ν M E f κ (e i) (e.permCongr π) = solo ν M E f ι i π := by
  simp [solo,slice_map]

lemma count_fin (π : Perm ι) : count π ≠ ∞ :=
  ENNReal.sum_ne_top.mpr (fun i _ => by split <;> simp)

lemma count_total (f : Stat) (n : ℕ) :
    total ν M E n (fun m b => m * f m b) =
      (n ! : ℝ≥0∞)⁻¹ * ∑ π : Perm (Fin n), ∑ i, solo ν M E f (Fin n) i π := by
  refine congrArg (_ * ·) (sum_congr rfl fun π _ => ?_)
  change slice ν M E (fun m b => m * f m b) π = _
  rw [show (∑ i, solo ν M E f (Fin n) i π) = count π * slice ν M E f π by
    simp only [count,solo,sum_mul,ite_mul,one_mul,zero_mul]]
  rw [slice,slice,← lintegral_const_mul' _ _ (count_fin π)]
  exact lintegral_congr fun v => mul_left_comm _ _ _

lemma total_one (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (n : ℕ) : total ν M E n (fun _ _ => 1) = part ν M E n := by
  simp only [total,slice,base,mul_one,part,sum_mul]
  exact congrArg ((n ! : ℝ≥0∞)⁻¹ * ·) (lintegral_finsetSum _ (fun π _ =>
    (measurable_links hM π).mul ((measurable_pairSum hE).neg.exp.ennreal_ofReal))).symm

end Bulk.AddOne
