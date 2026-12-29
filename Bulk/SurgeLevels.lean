module

public import Bulk.SurgeScar
public import Bulk.SurgeWitness

/-! # A common excess threshold for every failure count -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surge

open Block Wire Route Classical
open scoped ENNReal

variable {S T U : Finset Point} {b k i j l m t : ℕ} {x : Point}
    {p q c d : ℝ} {f g : (Point → Prop) → ℝ}

def η : ℝ := 1 / 65536

def margin (b t : ℕ) := (b:ℝ)^(23*t) / 8192

def cut (b t i : ℕ) :=
  2 * (vol b (height t - i) * η^(2^i : ℕ) + margin b t)

lemma height_eq (t : ℕ) : height t = 22*t := by unfold height;omega

lemma geom (hb : 2 ≤ b) (t : ℕ) :
    ((Finset.Icc 0 (8*t)).card:ℝ) * (vol b (8*t) * margin b t) ≤
      vol b (height t) / 8192 := by
  have hc : ((Finset.Icc 0 (8*t)).card:ℝ) ≤ (b:ℝ)^(8*t) := by
    have hh : 8*t + 1 ≤ b^(8*t) :=
      le_trans (show 8*t+1 ≤ 2^(8*t) from Nat.lt_two_pow_self) (Nat.pow_le_pow_left hb _)
    rw [Nat.card_Icc, Nat.sub_zero]
    exact_mod_cast hh
  refine le_trans (mul_le_mul_of_nonneg_right hc
    (by unfold vol margin;positivity)) ?_
  rw [margin,vol,vol,← pow_mul,← pow_mul,← mul_div_assoc,← mul_div_assoc,
    ← mul_assoc,← pow_add,← pow_add,height_eq]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀
    (by exact_mod_cast (show 1 ≤ b by omega)) (by omega)) (by norm_num)

lemma cut_total (hb : 2 ≤ b) (t : ℕ) :
    64 * ∑ i ∈ Finset.Icc 0 (8*t), vol b i * cut b t i ≤ vol b (height t) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have h1 (i) (hi : i ∈ Finset.Icc 0 (8*t)) : vol b i * cut b t i ≤
      2 * (vol b (height t) * η^(2^i : ℕ) + vol b (8*t) * margin b t) := by
    have hk := (Finset.mem_Icc.mp hi).2
    have he : vol b i * vol b (height t-i) = vol b (height t) := by
      rw [← size_add, Nat.add_sub_of_le (show i ≤ height t by unfold height;omega)]
    have hu : vol b i ≤ vol b (8*t) := pow_le_pow_right₀ (one_le_pow₀ hb') hk
    unfold cut
    linarith only [congrArg (· * η^(2^i : ℕ)) he,mul_le_mul_of_nonneg_right hu
      (show 0 ≤ margin b t by unfold margin; positivity)]
  have h2 := Finset.sum_le_sum h1
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul] at h2
  have h3 := double_tail (show 0 ≤ η by norm_num [η]) (by norm_num [η]) (8*t) 0
  rw [pow_zero,pow_one] at h3
  have hv := (size_pos (show 0 < b by omega) (height t)).le
  have h4 := mul_le_mul_of_nonneg_left h3 hv
  unfold η at h2 h4
  linarith only [h2,h4,hv,geom hb t]

lemma threshold (hb : 2 ≤ b) (ht : 42*b+1 ≤ t) (X : Point → Prop)
    (h : ∀ i ∈ Finset.Icc 0 (8*t), number b (height t-i) i X ≤ cut b t i) :
    clear b t (chosen b X) := by
  constructor
  · have h1 := h (8*t) (by simp)
    unfold cut height at h1
    rw [Nat.add_sub_cancel] at h1
    have h2 := Net.top_cost ht (show 0 ≤ η by norm_num [η]) (by norm_num [η])
    change 1024 * number b (14*t) (8*t) X ≤ _
    unfold margin at h1
    have h3 : (1:ℝ) ≤ (b:ℝ)^(23*t) :=
      one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
    linarith only [h1,h2,h3,show η = 1/65536 from rfl]
  · refine le_trans ?_ (cut_total hb t)
    refine mul_le_mul_of_nonneg_left ((all_steps _ _ _ _).trans ?_) (by norm_num)
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (h i hi) (by unfold vol;positivity)

end Bulk.Surge
