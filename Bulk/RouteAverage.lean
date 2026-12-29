module

public import Bulk.RouteGraph
public import Bulk.RouteMove

/-! # Finite averaging over the permissible rearrangements -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


open scoped ENNReal

variable {X : ι → Point} {u : State ι → ℝ≥0∞}

lemma sum_fixed (hu : Symmetric X u) (α β : Perm ι) (f : State ι → ℝ≥0∞) :
    (∑ t, u t * ENNReal.ofReal (coin X t α β) * f (move α β t)) =
      ∑ t, u t * ENNReal.ofReal (coin X t α β) * f t := by
  refine Eq.trans ?_ (Equiv.sum_comp (move α β) (fun t => u t * ENNReal.ofReal (coin X t α β) * f t))
  exact Finset.sum_congr rfl fun t _ => congrArg (· * f (move α β t)) (stationary hu t α β)

lemma power_eq (X : ι → Point) (t : State ι) (u : ℝ≥0∞) :
    u * ENNReal.ofReal (power t.1 (send X t.2) (receive X t.1 t.2)) =
      ∑ α, ∑ β, u * ENNReal.ofReal (coin X t α β) *
        ENNReal.ofReal (longest (move α β t).1) := by
  have he : power t.1 (send X t.2) (receive X t.1 t.2) =
      ∑ α, ∑ β, coin X t α β * longest (move α β t).1 := by
    simp only [power,avg,Finset.mul_sum,coin,mul_assoc];rfl
  have h (α β) : 0 ≤ coin X t α β * longest (move α β t).1 :=
    mul_nonneg (coin_nn _ _ _ _) (long_nn _)
  rw [he,ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => h _ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => h _ _),Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by rw [ENNReal.ofReal_mul (coin_nn _ _ _ _),mul_assoc]

lemma power_sum (hu : Symmetric X u) :
    (∑ t, u t * ENNReal.ofReal (power t.1 (send X t.2) (receive X t.1 t.2))) =
      ∑ t, u t * ENNReal.ofReal (longest t.1) := by
  simp_rw [power_eq]
  have permute (f : State ι → Perm ι → Perm ι → ℝ≥0∞) :
      (∑ t, ∑ α, ∑ β, f t α β) = ∑ α, ∑ β, ∑ t, f t α β := by
    rw [Finset.sum_comm];exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [permute]
  simp_rw [sum_fixed hu _ _ (fun t => ENNReal.ofReal (longest t.1))]
  rw [← permute]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he := congrArg ENNReal.ofReal (coin_sum X t)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => coin_nn X t _ _),
    ENNReal.ofReal_one] at he
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => coin_nn X t _ _)] at he
  simp only [← Finset.sum_mul,← Finset.mul_sum,he,mul_one]

end Bulk.Route
