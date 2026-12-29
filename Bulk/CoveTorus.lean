module

public import Bulk.CovePlane

/-! # Summing both winding vectors in the pair block -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

open Half

lemma pair_sum (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (x y a b : Space) :
    (Half.heat hv hL ht 2).1 (duo x y) (duo a b) =
      ∑' u : Fin 3 → ℤ, ∑' w : Fin 3 → ℤ,
        lifted v L t (duo x y) (duo (a+period L u) (b+period L w)) := by
  rw [heat_sum,← (Fin.consEquiv fun _ => Fin 3 → ℤ).tsum_eq,tsum_prod']
  refine tsum_congr fun u => ?_
  rw [← (Fin.consEquiv fun _ => Fin 3 → ℤ).tsum_eq,tsum_prod']
  refine tsum_congr fun w => ?_
  rw [tsum_fintype, Fintype.sum_unique]
  exact congrArg (lifted v L t (duo x y)) (by funext i; fin_cases i <;> rfl)

theorem torus_pair (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (x y a b : Space) (X Y : Vec Space n) :
    (Half.heat hv hL ht (n+2)).1 (put x (put y X)) (put a (put b Y)) ≤
      (Half.heat hv hL ht 2).1 (duo x y) (duo a b) * (Half.heat hv hL ht n).1 X Y := by
  rw [pair_sum,heat_sum,heat_sum,← (Fin.consEquiv fun _ => Fin 3 → ℤ).tsum_eq,
    tsum_prod',← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun u => ?_
  rw [← (Fin.consEquiv fun _ => Fin 3 → ℤ).tsum_eq,tsum_prod',← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun w => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ?_
  have he :
      (fun i => put a (put b Y) i + period L (put u (put w r) i)) =
      put (a+period L u) (put (b+period L w) (fun i => Y i + period L (r i))) := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  exact le_trans (congrArg (lifted v L t (put x (put y X))) he).le
    (plane_pair hv hL ht _ _ _ _ _ _)

end Bulk.Cove
