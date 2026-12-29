module

public import Bulk.RibbonSample
public import Bulk.RibbonCount
public import Bulk.RibbonAll

/-! # From eligible marks to the empirical mass of cycles longer than a fixed cutoff -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

open Wire Half
open BoseGas2D.Gas (orbit)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Finset ι} {k B : ℕ}
  {ε r : ℝ} {f : ℝ → ℝ}

def long (π : Perm ι) (B : ℕ) := univ.filter fun i => B < (orbit π i).card

def extraMass (π : Perm ι) (B : ℕ) (r : ℝ) := max 0 (rate (long π B) - r)

def leftover (P : Finset ι) (k : ℕ) (f : ℝ → ℝ) (π : Perm ι) :=
  avg law (fun σ => residual P.card f π (active π (draw P σ) k))

lemma amount_eligible (π : Perm ι) (P : Finset ι) (hk : B ≤ k) (σ : Perm ι) :
    ((active π (draw P σ) k).card:ℝ) ≤ amount P (long π B) σ := by
  apply Nat.cast_le.mpr
  refine card_le_card fun i hi => mem_inter.mpr ⟨?_,active_sub _ _ _ hi⟩
  exact mem_filter.mpr ⟨mem_univ _,hk.trans_lt (length_gt hi)⟩

lemma primitive_sample (π : Perm ι) (hm : 0 < P.card) (hk : B ≤ k) (hf : Probe f)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (he : 0 < ε) (hp : 1 ≤ ε^2 * P.card) :
    avg law (fun σ => P.card * primitive f ((active π (draw P σ) k).card/P.card)) ≤
      P.card * (primitive f r + extraMass π B r + ε) := by
  let C := long π B
  let m := (P.card:ℝ)
  have hm' : 0 < m := by unfold m; positivity
  have h (σ : Perm ι) :
      let a := ((active π (draw P σ) k).card:ℝ) / m
      m * primitive f a ≤ m * (primitive f r + extraMass π B r) +
        |amount P C σ - m * rate C| := by
    intro a
    let z := |amount P C σ - m * rate C|
    have hz : 0 ≤ z := abs_nonneg _
    have hu : a ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by unfold a; positivity,(div_le_one hm').mpr (Nat.cast_le.mpr (active_card P π k σ))⟩
    have hh : a ≤ r + (extraMass π B r + z / m) := by
      have h₁ : rate C - r ≤ extraMass π B r := le_max_right _ _
      have h₂ : amount P C σ - m * rate C ≤ z := le_abs_self _
      have h₃ : ((active π (draw P σ) k).card:ℝ) ≤ amount P C σ := amount_eligible π P hk σ
      rw [← add_assoc,div_le_iff₀ hm',add_mul,div_mul_cancel₀ _ hm'.ne']
      linarith [mul_le_mul_of_nonneg_left h₁ hm'.le]
    have ht := mul_le_mul_of_nonneg_left (primitive_le hf hu hr
      (add_nonneg (show 0 ≤ extraMass π B r from le_max_left _ _) (div_nonneg hz hm'.le)) hh) hm'.le
    rw [← add_assoc,mul_add,mul_div_cancel₀ _ hm'.ne'] at ht
    exact ht
  have hu := (unit (ι:=ι)).mono h
  rw [avg_add,unit.const] at hu
  rw [mul_add]
  exact hu.trans (add_le_add le_rfl ((amount_dev P C he hp).trans_eq (mul_comm _ _)))

def labelProbe (f : ℝ → ℝ) (π : Perm ι) :=
  (∑ i, f (rate (orbit π i))) / Fintype.card ι

def sampleError (P : Finset ι) (k : ℕ) := 2*k*rate P + k/(Fintype.card ι:ℝ)

lemma project [Nonempty ι] (π : Perm ι) (hm : 0 < P.card) (hk : B ≤ k) (hf : Probe f)
    (hg : ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t))
    (hr : r ∈ Set.Icc (0:ℝ) 1) (he : 0 < ε) (hp : 1 ≤ ε^2 * P.card) :
    P.card * labelProbe f π ≤ leftover P k f π +
      P.card * (primitive f r + extraMass π B r + ε + sampleError P k) := by
  have h := mul_le_mul_of_nonneg_left (sample π k hm hf hg) (Nat.cast_nonneg (α:=ℝ) P.card)
  rw [mul_add,← avg_left] at h
  simp_rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne' : (P.card:ℝ) ≠ 0)] at h
  unfold leftover residual
  rw [avg_sub]
  unfold labelProbe sampleError
  linarith only [h,primitive_sample π hm hk hf hr he hp]

end Bulk.Ribbon
