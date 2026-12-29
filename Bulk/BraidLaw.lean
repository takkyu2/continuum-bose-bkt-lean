module

public import Bulk.BraidBound

/-! # Integrate over both output shuffles without normalizing the marked assignment -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route.Braid
open Bulk.Block Bulk.Wire Classical Sum Bulk.Net Bulk.Net.Mosaic
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}
    {X : ι → Point} {c : ι → Paint} {d : Way} {u : ι → ι → ℝ} {K B ε : ℝ}


variable {f : State ι → ℝ} {w : State ι → ℝ≥0∞}

lemma pool_eq (hn : ∀ t, 0 ≤ f t) (X : ι → Point) (t : State ι) (u : ℝ≥0∞) :
    u * ENNReal.ofReal (poolAvg X t f) =
      ∑ α, ∑ β, u * ENNReal.ofReal (coin X t α β) *
        ENNReal.ofReal (f (move α β t)) := by
  have he : poolAvg X t f =
      ∑ α, ∑ β, coin X t α β * f (move α β t) := by
    simp only [poolAvg,avg,Finset.mul_sum,coin,mul_assoc]
  have h (α β) : 0 ≤ coin X t α β * f (move α β t) :=
    mul_nonneg (coin_nn _ _ _ _) (hn _)
  rw [he,ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => h _ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => h _ _),Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by rw [ENNReal.ofReal_mul (coin_nn _ _ _ _),mul_assoc]

lemma pool_sum (hn : ∀ t, 0 ≤ f t) (hu : Symmetric X w) :
    (∑ t, w t * ENNReal.ofReal (poolAvg X t f)) =
      ∑ t, w t * ENNReal.ofReal (f t) := by
  simp_rw [pool_eq hn]
  have permute (f : State ι → Perm ι → Perm ι → ℝ≥0∞) :
      (∑ t, ∑ α, ∑ β, f t α β) = ∑ α, ∑ β, ∑ t, f t α β := by
    rw [Finset.sum_comm];exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [permute]
  simp_rw [sum_fixed hu _ _ (fun t => ENNReal.ofReal (f t))]
  rw [← permute]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he := congrArg ENNReal.ofReal (coin_sum X t)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => coin_nn X t _ _),
    ENNReal.ofReal_one] at he
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => coin_nn X t _ _)] at he
  simp only [← Finset.sum_mul,← Finset.mul_sum,he,mul_one]


theorem law [Nonempty ι] (he : Refined b m ε) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hu : Pay u) (hw : Symmetric X w) (hl : ∀ t, w t ≠ 0 → Located b j X t.2 d K) :
    ENNReal.ofReal B * (∑ t, w t * ENNReal.ofReal (income u d t)) ≤
      (∑ t, w t * ENNReal.ofReal (pairs u d t)) +
        ENNReal.ofReal (tax b m j ε K B) * (∑ t, w t) +
        ENNReal.ofReal (B*K) *
          (∑ t, w t * ENNReal.ofReal (4 * Route.deficit b m j X t.2)) := by
  rw [← pool_sum (hu.income_nn d) hw,← pool_sum (pairs_nn u d) hw,
    Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases ht : w t = 0
  · simp [ht]
  have h := ENNReal.ofReal_le_ofReal (point he hk hb hu (hl t ht))
  rw [ENNReal.ofReal_mul hb] at h
  have h' := (h.trans ENNReal.ofReal_add_le).trans
    (add_le_add ENNReal.ofReal_add_le le_rfl)
  rw [ENNReal.ofReal_mul (mul_nonneg hb hk)] at h'
  rw [mul_left_comm,mul_comm (ENNReal.ofReal (tax _ _ _ _ _ _)) (w t),mul_left_comm (ENNReal.ofReal (B*K)),
    ← mul_add,← mul_add]
  exact mul_le_mul_right h' _

end Bulk.Route.Braid
