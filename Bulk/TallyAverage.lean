module

public import Bulk.TallyPower

/-! # Resampling with the marks carried by the moved rows -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tally
open Block Wire Route Classical Sum
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ} {π α β : Perm ι}
    {W T : Finset ι} {X : ι → Point} {c : ι → Paint}
variable {u : State ι → ℝ≥0∞}


lemma payout_eq (X : ι → Point) (t : State ι) (u : ℝ≥0∞) :
    u * ENNReal.ofReal (payout X t) =
      ∑ α, ∑ β, u * ENNReal.ofReal (coin X t α β) *
        ENNReal.ofReal (proceeds (move α β t)) := by
  have he : payout X t =
      ∑ α, ∑ β, coin X t α β * proceeds (move α β t) := by
    simp only [payout,avg,Finset.mul_sum,coin,mul_assoc]
  have h (α β) : 0 ≤ coin X t α β * proceeds (move α β t) :=
    mul_nonneg (coin_nn _ _ _ _) (score_nn _ _)
  rw [he,ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => h _ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => h _ _),Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by rw [ENNReal.ofReal_mul (coin_nn _ _ _ _),mul_assoc]

lemma payout_sum (hu : Symmetric X u) :
    (∑ t, u t * ENNReal.ofReal (payout X t)) =
      ∑ t, u t * ENNReal.ofReal (proceeds t) := by
  simp_rw [payout_eq]
  have permute (f : State ι → Perm ι → Perm ι → ℝ≥0∞) :
      (∑ t, ∑ α, ∑ β, f t α β) = ∑ α, ∑ β, ∑ t, f t α β := by
    rw [Finset.sum_comm];exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [permute]
  simp_rw [sum_fixed hu _ _ (fun t => ENNReal.ofReal (proceeds t))]
  rw [← permute]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he := congrArg ENNReal.ofReal (coin_sum X t)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => coin_nn X t _ _),
    ENNReal.ofReal_one] at he
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => coin_nn X t _ _)] at he
  simp only [← Finset.sum_mul,← Finset.mul_sum,he,mul_one]

end Bulk.Tally
