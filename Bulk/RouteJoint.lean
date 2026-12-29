module

public import Bulk.RouteDraw

/-! # Estimating prescribed shortages on a collection of distinct sites -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


variable {w : ι → Paint → ℝ} {X : ι → Point} {T : Finset Point} {r : ℝ} {M : ℕ}

omit [DecidableEq ι] in
lemma group_prod (X : ι → Point) (T : Finset Point) (f : ι → ℝ) :
    ∏ i, (if X i ∈ T then f i else 1) = ∏ z ∈ T, ∏ i ∈ column X z, f i := by
  unfold column
  simp_rw [Finset.prod_filter]
  rw [Finset.prod_comm (s := T)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

lemma draw_columns (X : ι → Point) (T : Finset Point) (f : Point → Way)
    (hw : ∀ i, UnitLaw (w i)) :
    avg (draw w) (fun c => ∏ z ∈ T, ∏ i ∈ column X z, rebate (f z) (c i)) =
      ∏ z ∈ T, ∏ i ∈ column X z, avg (w i) (rebate (f z)) := by
  let u := fun i c => if X i ∈ T then rebate (f (X i)) c else 1
  have h (c : ι → Paint) :
      (∏ z ∈ T, ∏ i ∈ column X z, rebate (f z) (c i)) = draw u c := by
    rw [draw]
    unfold u
    rw [group_prod X T (fun i => rebate (f (X i)) (c i))]
    exact Finset.prod_congr rfl fun z _ => Finset.prod_congr rfl fun i hi => by
      rw [(Finset.mem_filter.mp hi).2]
  simp_rw [h]
  rw [draw_prod]
  have h' (i) : avg (w i) (u i) =
      if X i ∈ T then avg (w i) (rebate (f (X i))) else 1 := by
    by_cases he : X i ∈ T
    · simp [u,he]
    · simp [u,he,(hw i).const]
  simp_rw [h']
  rw [group_prod X T (fun i => avg (w i) (rebate (f (X i))))]
  exact Finset.prod_congr rfl fun z _ => Finset.prod_congr rfl fun i hi => by
    rw [(Finset.mem_filter.mp hi).2]

/-- A joint marking law dominated on product tests that equal one on bare rows. -/
structure RebateLaw (w : ι → Paint → ℝ) (a : (ι → Paint) → ℝ) : Prop where
  rows : ∀ i, UnitLaw (w i)
  unit : UnitLaw a
  compare : ∀ f : ι → Paint → ℝ, (∀ i, f i none = 1) → (∀ i x, 0 ≤ f i x) →
    (∀ i x, f i x ≤ 1) → avg a (draw f) ≤ avg (draw w) (draw f)

variable {a : (ι → Paint) → ℝ}

lemma independent (hw : ∀ i, UnitLaw (w i)) : RebateLaw w (draw w) :=
  ⟨hw,draw_unit hw,fun _ _ _ _ => le_rfl⟩

lemma RebateLaw.columns (ha : RebateLaw w a) (X : ι → Point) (T : Finset Point) (f : Point → Way) :
    avg a (fun c => ∏ z ∈ T, ∏ i ∈ column X z, rebate (f z) (c i)) ≤
      ∏ z ∈ T, ∏ i ∈ column X z, avg (w i) (rebate (f z)) := by
  rw [← draw_columns X T f ha.rows]
  let u := fun i c => if X i ∈ T then rebate (f (X i)) c else 1
  have h (c : ι → Paint) :
      (∏ z ∈ T, ∏ i ∈ column X z, rebate (f z) (c i)) = draw u c := by
    rw [draw]
    unfold u
    rw [group_prod X T (fun i => rebate (f (X i)) (c i))]
    exact Finset.prod_congr rfl fun z _ => Finset.prod_congr rfl fun i hi => by
      rw [(Finset.mem_filter.mp hi).2]
  simp_rw [h]

  refine ha.compare u ?_ ?_ ?_
  · intro i; simp [u,rebate]
  · intro i x;unfold u;split;exact rebate_nn _ _;exact zero_le_one
  · intro i x;unfold u rebate;split_ifs <;>norm_num

lemma joint (X : ι → Point) (T : Finset Point) (m : ℕ) (f : Point → Way)
    (ha : RebateLaw w a) (h : ∀ z ∈ T, Ready X w r M z) :
    chance a (fun c => ∀ z ∈ T, (bunch X c z (f z)).card < 8*m) ≤
      ((2:ℝ)^(8*m) * (1-r/2)^M)^T.card := by
  have hw := ha.rows
  let κ := (2:ℝ)^(8*m)
  have hn (c : ι → Paint) (z) : 0 ≤ ∏ i ∈ column X z, rebate (f z) (c i) :=
    Finset.prod_nonneg fun _ _ => rebate_nn _ _
  have he (c : ι → Paint) : mark (∀ z ∈ T, (bunch X c z (f z)).card < 8*m) ≤
      κ^T.card * ∏ z ∈ T, ∏ i ∈ column X z, rebate (f z) (c i) := by
    rw [← Finset.prod_const,← Finset.prod_mul_distrib]
    by_cases ht : ∀ z ∈ T, (bunch X c z (f z)).card < 8*m
    · rw [mark_true ht]
      refine le_trans (le_of_eq (show (1:ℝ) = ∏ _z ∈ T,(1:ℝ) by simp)) ?_
      refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun z hz => ?_
      rw [rebate_prod,one_div,inv_pow,← div_eq_mul_inv,one_le_div (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (ht z hz).le
    · rw [mark_false ht]
      exact Finset.prod_nonneg fun z _ => mul_nonneg (by unfold κ; positivity) (hn c z)
  refine (ha.unit.mono he).trans ?_
  rw [avg_left,mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold κ;positivity)
  refine (ha.columns X T f).trans ?_
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀
    (fun _ _ => Finset.prod_nonneg fun i _ => (hw i).nonneg (rebate_nn _))
    (fun z hz => estimate_column hw (h z hz) _)

end Bulk.Route
