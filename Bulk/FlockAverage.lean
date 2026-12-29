module

public import Bulk.FlockLength
public import Bulk.RouteAverage
public import Bulk.FlockFloor

/-! # Rank statistics survive averaging of the double shuffle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Block Wire Route Classical
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Point} {u : State ι → ℝ≥0∞}
variable (r : ℕ) [NeZero r]

def ranked (π : Perm ι) := lengthAt r π / seed r

lemma ranked_nn (π : Perm ι) : 0 ≤ ranked r π := div_nonneg (length_nn _ _) (seed_pos _).le

lemma ranked_eq (π : Perm ι) : seed r * ranked r π = lengthAt r π :=
  mul_div_cancel₀ _ (seed_pos r).ne'

def powerR (π : Perm ι) (f g : ι → Point ⊕ ι) :=
  avg (shuffle f) fun α => avg (shuffle g) fun β => ranked r (β * π * α)

lemma powerR_eq (X : ι → Point) (t : State ι) (u : ℝ≥0∞) :
    u * ENNReal.ofReal (powerR r t.1 (send X t.2) (receive X t.1 t.2)) =
      ∑ α, ∑ β, u * ENNReal.ofReal (coin X t α β) *
        ENNReal.ofReal (ranked r (move α β t).1) := by
  have he : powerR r t.1 (send X t.2) (receive X t.1 t.2) =
      ∑ α, ∑ β, coin X t α β * ranked r (move α β t).1 := by
    simp only [powerR,avg,Finset.mul_sum,coin,mul_assoc];rfl
  have h (α β) : 0 ≤ coin X t α β * ranked r (move α β t).1 :=
    mul_nonneg (coin_nn _ _ _ _) (ranked_nn r _)
  rw [he,ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => h _ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => h _ _),Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by rw [ENNReal.ofReal_mul (coin_nn _ _ _ _),mul_assoc]

lemma powerR_sum (hu : Symmetric X u) :
    (∑ t, u t * ENNReal.ofReal (powerR r t.1 (send X t.2) (receive X t.1 t.2))) =
      ∑ t, u t * ENNReal.ofReal (ranked r t.1) := by
  simp_rw [powerR_eq r]
  have permute (f : State ι → Perm ι → Perm ι → ℝ≥0∞) :
      (∑ t, ∑ α, ∑ β, f t α β) = ∑ α, ∑ β, ∑ t, f t α β := by
    rw [Finset.sum_comm];exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [permute]
  simp_rw [sum_fixed hu _ _ (fun t => ENNReal.ofReal (ranked r t.1))]
  rw [← permute]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he := congrArg ENNReal.ofReal (coin_sum X t)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => coin_nn X t _ _),
    ENNReal.ofReal_one] at he
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => coin_nn X t _ _)] at he
  simp only [← Finset.sum_mul,← Finset.mul_sum,he,mul_one]

end Bulk.Flock
