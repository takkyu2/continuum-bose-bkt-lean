module

public import Bulk.RouteMarked

/-! # Lower bound on the largest cycle for an unnormalized sum over matchings -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


open scoped ENNReal
namespace Table

variable {p r : ℝ} {M : ℕ}

def Supply (D : Table ι) (M : ℕ) (π : Perm ι) (z : Point) :=
  ∃ I ⊆ column D.cell z, I.card = M ∧ ∀ i ∈ I, ∀ d, D.Eligible i (π i) d

variable {D : Table ι}

theorem Bounded.bound [Nonempty ι] (h : D.Bounded r) (hc : Calibrated b m)
    (F : Perm ι → Point → Prop) (hp : 0 ≤ p) (ht : Tail m M r p)
    (hs : ∀ π, D.total π ≠ 0 → ∀ z ∈ region b j, ¬F π z → D.Supply M π z) :
    (∑ π, D.total π) * ENNReal.ofReal (3 * (m:ℝ) * vol b j) ≤
      (∑ π, D.total π * ENNReal.ofReal (longest π)) +
      ∑ U ∈ (region b j).powerset, toll b m j p U *
        ∑ π, (if ∀ z ∈ U, F π z then D.total π else 0) := by
  refine supply_bound hc F (u := D.total) (w := D.law r)
    (fun π => independent (w := D.law r π) (fun i => h.unit _ _)) h.symmetric h.le hp ht ?_
  intro π he z hz hf
  obtain ⟨I,h1,h2,h3⟩ := hs π he z hz hf
  exact ⟨I,h1,h2,fun i hi d => h.offered (h3 i hi d)⟩

end Table

end Bulk.Route
