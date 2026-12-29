module

public import Bulk.SpreadMesh
public import Bulk.SpreadLower
public import Bulk.LocalCapacity

/-! # Paying both local penalties from the same kinetic estimate -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Spread

open MeasureTheory Finset Classical Metric
open scoped ENNReal
open FieldBound Local

variable {n m : ℕ} {A L r d M : ℝ} {v : Space → ℝ≥0∞}

variable {k : ℕ} [NeZero k] {b t q : ℝ} {f : (Fin n → Space) → ℝ}

theorem Strength.all (hh : Strength v L m t q) (hL : 0 < L) (hq : 0 ≤ q)
    (ht : 0 < t) (ht' : t ≤ 1) (hs : 1 ≤ L/k)
    (hb : 1458 * (L/k)^3 ≤ b*t^3) (hM : 0 ≤ M) (hf : IsNice L f) :
    q * (∫ X in cells (Fin n) L, charge L M b k X * f X ^ 2) ≤
      2⁻¹ * formEnergy L (energy v L m) f := by
  obtain ⟨B,hB⟩ := (charge_pot (n:=n) hL M b k).bounded
  have hi := hf.sq.integrableOn_mul hL (charge_pot hL M b k).measurable hB
  obtain ⟨A,C,hu,hc,hd⟩ := hh n
  have h₁ := setIntegral_mono_on (hi.const_mul (1024*q))
    (bill_int hu hL hf) (measurableSet_cells _)
    (fun X hX => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (charge_limit L hM b k X) (by positivity)).trans
        (collect hL hu hq ht ht' hb hs hc _ X hX)) (sq_nonneg _))
  rw [integral_const_mul,← bill_eq hu hL hf] at h₁
  linarith only [h₁.trans (hd f hf)]

theorem Strength.box (hh : Strength v L m t q) (hL : 0 < L) (hq : 0 ≤ q)
    (ht : 0 < t) (ht' : t ≤ 1) (hs : 1 ≤ L/k) {s : ℕ}
    (hb : 1458 * (L/k)^3 ≤ (s:ℝ)^2*t^3) (n : ℕ) : BoxCost v L m k s q n := by
  intro B D hD f hf
  have hn := isNice_of_isTrial hf
  obtain ⟨A,C,hu,hc,hd⟩ := hh n
  have hx (X : Fin n → Space) (hX : X ∈ cells (Fin n) L) :
      1024*q * (n - B.card * s ^ 2 : ℝ) * f X ^ 2 ≤ (∑ i, C i X) * f X ^ 2 := by
    by_cases h : ∀ i, X i ∈ D
    · have he : boxCount L k B X = n := by
        unfold boxCount
        rw [filter_true_of_mem (fun i _ => hD _ (h i)),card_univ,Fintype.card_fin]
      have hp := collect hL hu hq ht ht' hb hs hc B X hX
      rw [he] at hp
      exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    · push Not at h
      obtain ⟨i,hi⟩ := h
      rw [isTrial_eq_zero (i := i) hf hi]
      simp
  have h₁ := setIntegral_mono_on ((hn.sq.integrableOn hL).const_mul
    (1024*q * (n - B.card * s ^ 2 : ℝ))) (bill_int hu hL hn) (measurableSet_cells _) hx
  rw [integral_const_mul,← bill_eq hu hL hn] at h₁
  linarith only [h₁.trans (hd f hn)]

end Bulk.Spread
