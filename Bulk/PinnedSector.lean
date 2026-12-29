module

public import Bulk.TurnPair

/-! # Unnormalized restriction to an arbitrary event of the total winding -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk

open scoped ENNReal
open BoseGas2D.Gas (orbit)

open Classical in
def sectorMean (v : Space → ℝ≥0∞) (L T : ℝ) (N : ℕ) (E : Set (Fin 3 → ℤ))
    (F : Perm (Fin N) → ℝ) : ℝ :=
  boseMean v L T N (fun π u => F π * (if ∑ i, u i ∈ E then 1 else 0))
def sectorCycles (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (E : Set (Fin 3 → ℤ)) (d : ℝ) : Prop :=
  let Q := sectorMean v L T (n+1) E
  let P := Q (fun _ => 1)
  d*P ≤ Q (fun π => if d*(n+1) ≤ ((orbit π ⟨0, Nat.succ_pos n⟩).card:ℝ) then 1 else 0) ∧
  d^2/((2:ℕ):ℝ)*P ≤ Q (fun π => (∑ i, (((orbit π i).card-1:ℕ):ℝ)) / (((n+1:ℕ):ℝ)*n))

end Bulk
