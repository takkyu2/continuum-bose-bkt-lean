module

public import Mathlib

/-! # Finite uniform averages as a difference of split and join tests -/

@[expose] public section
noncomputable section
open Finset
namespace Bulk.Half

/-- A nondecreasing function with slope at most one on the unit interval. -/
structure Probe (f : ℝ → ℝ) : Prop where
  zero : f 0 = 0
  slope : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ 1 → 0 ≤ f y - f x ∧ f y - f x ≤ y-x

variable {f : ℝ → ℝ} {r d : ℕ}

def suffix (f : ℝ → ℝ) (d r : ℕ) :=
  (∑ l ∈ Ico r (d+1), f (l/d)) / ((d:ℝ)+1-r)

def bias (f : ℝ → ℝ) (d r : ℕ) :=
  if r < d then (d:ℝ) * (suffix f d (r+1) - suffix f d r) else 0

lemma suffix_step (hr : r ≤ d) :
    ((d:ℝ)+1-r) * suffix f d r = f (r/d) + ((d:ℝ)-r) * suffix f d (r+1) := by
  have hp : (r:ℝ) ≤ d := by exact_mod_cast hr
  unfold suffix
  rw [mul_div_cancel₀ _ (by linarith),sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hr)]
  push_cast
  by_cases h : r = d
  · subst r
    simp
  have hne : (d:ℝ)-r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)
  rw [show (d:ℝ)+1-(r+1) = (d:ℝ)-r by ring,mul_div_cancel₀ _ hne]

lemma bias_diff (hr : r ≤ d) :
    ((d:ℝ)-r) * bias f d r = d * (suffix f d r - f (r/d)) := by
  have h := suffix_step (f:=f) hr
  unfold bias
  split
  · linear_combination - (d:ℝ) * h
  · have : r = d := by omega
    subst r
    simp at h
    simp [h]

lemma bias_unit (hf : Probe f) (d r : ℕ) :
    0 ≤ bias f d r ∧ bias f d r ≤ 1 := by
  by_cases h : r < d
  · have he : (r:ℝ) < d := by exact_mod_cast h
    have hd : (0:ℝ) < d := by linarith [Nat.cast_nonneg (α:=ℝ) r]
    have hc : 0 < (d:ℝ)+1-r := by linarith
    have hl (l : ℕ) (hl : l ∈ Ico r (d+1)) :
        f (r/d) ≤ f (l/d) ∧ f (l/d) ≤ f (r/d) + (d-r)/d := by
      obtain ⟨ha,hb⟩ := mem_Ico.mp hl
      have hu : (l:ℝ)/d ≤ 1 := (div_le_one hd).mpr (by exact_mod_cast Nat.le_of_lt_succ hb)
      have hs := hf.slope (x:=(r:ℝ)/d) (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast ha) hd.le) hu
      rw [sub_div,div_self hd.ne']
      constructor <;> linarith
    have hcard : ((Ico r (d+1)).card:ℝ) = (d:ℝ)+1-r := by
      rw [Nat.card_Ico,Nat.cast_sub (by omega)]
      push_cast
      rfl
    have hm := sum_le_sum (s:=Ico r (d+1)) fun l hl' => (hl l hl').1
    have hM := sum_le_sum (s:=Ico r (d+1)) fun l hl' => (hl l hl').2
    rw [sum_const,nsmul_eq_mul,hcard,mul_comm] at hm
    rw [sum_const,nsmul_eq_mul,hcard,mul_comm] at hM
    have h₁ : f (r/d) ≤ suffix f d r := (le_div_iff₀ hc).mpr hm
    have h₂ : suffix f d r ≤ f (r/d) + (d-r)/d := (div_le_iff₀ hc).mpr hM
    have h₃ := bias_diff (f:=f) h.le
    have hp := sub_pos.mpr he
    constructor
    · exact nonneg_of_mul_nonneg_right ((mul_nonneg hd.le (sub_nonneg.mpr h₁)).trans h₃.ge) hp
    apply le_of_mul_le_mul_left _ hp
    rw [h₃,mul_one]
    exact (mul_le_mul_of_nonneg_left (by linarith : suffix f d r - f (r/d) ≤ (d-r)/d)
      hd.le).trans_eq (mul_div_cancel₀ _ hd.ne')
  simp [bias,h]

lemma bias_sum (hr : 1 ≤ r) (hs : r ≤ d) :
    ∑ l ∈ Ico 1 r, bias f d l = d * (suffix f d r - suffix f d 1) := by
  induction r,hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    rw [sum_Ico_succ_top hr,ih (by omega),bias,ite_eq_left (show r < d by omega)]
    ring

lemma bias_identity (hr : 1 ≤ r) (hs : r ≤ d) :
    d * f (r/d) + ((d:ℝ)-r) * bias f d r =
      d * suffix f d 1 + ∑ l ∈ Ico 1 r, bias f d l := by
  rw [bias_sum hr hs,bias_diff hs]
  ring

end Bulk.Half
