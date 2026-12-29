module

public import Bulk.LocalCharges

/-! # Local translation lower bound without a support assumption -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal

variable {w : Space → ℝ≥0∞} {r ρ L A : ℝ} {n m : ℕ}
variable {k : ℕ} [NeZero k] {d M b : ℝ}

lemma kept (u : Window w r) (hw : Measurable w) (he : ∀ x, w (-x) = w x)
    (ha : 0 < A) (hρ : 1 ≤ ρ) (hm : 1 ≤ m) (hL : 0 < L)
    (hd : 0 < d) (hd' : 2/d ≤ u.δ) (B : Finset (Fin 3 → ZMod k))
    (X : Fin n → Space) (hX : X ∈ cells (Fin n) L) :
    A * volume.real u.K * (boxCount L k B X - (mesh d L B).card * (A*ρ/u.η+1) : ℝ) ≤
      ∫ z in u.U, spent (scaled w ρ) L A m X z := by
  have hη := u.pos
  have hρ' := one_pos.trans_le hρ
  let I := univ.filter (fun i => boxOf L k (X i) ∈ B)
  let W (i : Fin n) := ∫ z in u.U, clip (scaled w ρ) L A m i (X+Pi.single i z)
  have hW (i : Fin n) : 0 ≤ W i := integral_nonneg fun z => (clip_range ha.le i _).1
  unfold spent
  rw [integral_finsetSum _ (fun i _ => clip_int u hw ha.le L ρ m i X)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun i _ _ => hW i))
  refine selected I (mesh d L B) (fun i => part d L k (X i))
    (fun i hi => mem_mesh hd hL (hX i) (mem_filter.mp hi).2) W hW
    (mul_nonneg ha.le measureReal_nonneg) (by positivity) ?_
  intro i J hj hj'
  exact crowded u hw he ha hρ hm L X i J hj
    (fun j h => (diam hd hL (hX i) (hX j) (hj' j h)).trans_le hd')

lemma collected (u : Window w r) (hw : Measurable w) (he : ∀ x, w (-x) = w x)
    (ha : 0 < A) (hρ : 1 ≤ ρ) (hm : 1 ≤ m) (hL : 0 < L)
    (hd : 0 < d) (hd' : 2/d ≤ u.δ) (hs : 1 ≤ L/k) (hM : 0 ≤ M)
    (hb : (d+1)^3 * (A*ρ/u.η+1) * (L/k)^3 ≤ b)
    (X : Fin n → Space) (hX : X ∈ cells (Fin n) L) :
    A * volume.real u.K * charge L M b k X ≤
      ∫ z in u.U, spent (scaled w ρ) L A m X z := by
  have hη := u.pos
  have hρ' := one_pos.trans_le hρ
  let B := busy L M k X
  refine le_trans ?_ (kept u hw he ha hρ hm hL hd hd' B X hX)
  refine mul_le_mul_of_nonneg_left ((charge_limit L hM b k X).trans
    (sub_le_sub_left ?_ _)) (mul_nonneg ha.le measureReal_nonneg)
  refine (mul_le_mul_of_nonneg_right (mesh_size hd hs B)
    (by positivity : 0 ≤ A*ρ/u.η+1)).trans ?_
  convert mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg B.card) using 1
  ring

end Bulk.Local
