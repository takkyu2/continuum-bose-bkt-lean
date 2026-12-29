module

public import Bulk.TallyEstimate

/-! # The actual two-end matching weights restrict the count to available rows -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tally
open Block Wire Route Classical Sum
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ} {π α β : Perm ι}
    {W T : Finset ι} {X : ι → Point} {c : ι → Paint}
variable {p r : ℝ} {M : ℕ} {D : Table ι}


theorem table [Nonempty ι] (h : D.Bounded r) (hc : Calibrated b m)
    (W : Finset ι) (hsupp : ∀ i, D.startOK i → i ∈ W)
    (F : Perm ι → Point → Prop) (hp : 0 ≤ p) (ht : Tail m M r p)
    (hs : ∀ π, D.total π ≠ 0 → ∀ z ∈ region b j, ¬F π z → D.Supply M π z) :
    (∑ π, D.total π) * ENNReal.ofReal (3 * (m:ℝ) * vol b j) ≤
      (∑ π, D.total π * ENNReal.ofReal (score W π)) +
      ∑ U ∈ (region b j).powerset, toll b m j p U *
        ∑ π, (if ∀ z ∈ U, F π z then D.total π else 0) := by
  refine estimate hc F (u := D.total) (w := D.law r)
    (fun π => independent (w := D.law r π) (fun i => h.unit _ _)) h.symmetric W ?_ h.le hp ht ?_
  · intro t ht i hi
    have ha : D.Allowed t := Classical.byContradiction fun hx => ht (h.outside hx)
    obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hi).2
    exact hsupp i (ha _ _ hd).1
  intro π he z hz hf
  obtain ⟨I,h1,h2,h3⟩ := hs π he z hz hf
  exact ⟨I,h1,h2,fun i hi d => h.offered (h3 i hi d)⟩

end Bulk.Tally
