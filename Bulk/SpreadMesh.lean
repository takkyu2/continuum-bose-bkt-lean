module

public import Bulk.SpreadRow
public import Bulk.LocalCharges

/-! # One other label suffices in each small cube -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Spread

open MeasureTheory Finset Classical Metric
open scoped ENNReal
open FieldBound Local

variable {n m : ℕ} {A L r d M : ℝ} {v : Space → ℝ≥0∞}

variable {k : ℕ} [NeZero k] {t q b : ℝ} {C : Rows n}

lemma pack (ht : 0 < t) (ht' : t ≤ 1) (hb : 1458 * (L/k)^3 ≤ b*t^3)
    (hs : 1 ≤ L/k) (B : Finset (Fin 3 → ZMod k)) :
    ((mesh (8/t) L B).card:ℝ) * (1+1) ≤ B.card * b := by
  have hd : 0 < 8/t := by positivity
  have h : 8/t+1 ≤ 9/t := by field_simp;linarith
  refine (mul_le_mul_of_nonneg_right (mesh_size hd hs B) (by positivity : 0 ≤ (1:ℝ)+1)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hs0 := one_pos.trans_le hs
  calc
    _ ≤ (9/t)^3*(L/k)^3*(1+1) := by gcongr
    _ = 1458 * (L/k)^3 / t^3 := by ring
    _ ≤ b := (div_le_iff₀ (by positivity)).mpr hb

lemma collect (hL : 0 < L) (hu : Safe C L A) (hq : 0 ≤ q) (ht : 0 < t) (ht' : t ≤ 1)
    (hb : 1458 * (L/k)^3 ≤ b*t^3) (hs : 1 ≤ L/k)
    (hc : ∀ i j, i ≠ j → ∀ X : Fin n → Space, ‖X i - X j‖ < t/4 → 1024*q ≤ C i X)
    (B : Finset (Fin 3 → ZMod k)) (X : Fin n → Space) (hX : X ∈ cells (Fin n) L) :
    1024*q * (boxCount L k B X - B.card * b : ℝ) ≤ ∑ i, C i X := by
  let I := univ.filter (fun i => boxOf L k (X i) ∈ B)
  have hd : 0 < 8/t := by positivity
  have hn : 0 ≤ 1024*q := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (pack ht ht' hb hs B) _) hn)
    (le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun i _ _ => hu.nn i X)))
  refine selected I (mesh (8/t) L B) (fun i => part (8/t) L k (X i))
    (fun i hi => mem_mesh hd hL (hX i) (mem_filter.mp hi).2) (fun i => C i X) (fun i => hu.nn _ _)
    hn zero_le_one ?_
  intro i J hi hJ hj
  have hj' : 1 ≤ J.card := by exact_mod_cast hj
  obtain ⟨j,hj⟩ := card_pos.mp hj'
  have hij : i ≠ j := fun he => hi (he ▸ hj)
  exact hc i j hij X ((diam hd hL (hX i) (hX j) (hJ j hj)).trans_eq (by field_simp;ring))

end Bulk.Spread
