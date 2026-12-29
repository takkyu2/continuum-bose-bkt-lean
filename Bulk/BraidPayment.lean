module

public import Bulk.BraidTable

/-! # Same-cycle mass for a sampled subset of rows with exclusion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route.Table
open Bulk.Wire Bulk.Prune Bulk.Block Classical MeasureTheory
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j M : ℕ}
  {D : Table ι} {g : D.Gas} {π : Perm ι} {r ε p η K B : ℝ} {d : Way} {i k : ι} {S U : Finset ι}


theorem Fine.compare [Nonempty ι] (h : Fine g r η) (he : Net.Refined b m ε)
    (hk : 0 ≤ K) (hb : 0 ≤ B) (hc : Covered D S b j K)
    (F : Perm ι → Point → Prop) (hp : 0 ≤ p) (ht : Tail m M r p)
    (hs : ∀ π, ∀ z ∈ region b j, ¬F π z → D.Supply M π z)
    (R : Perm ι → Finset ι) (hd : ∀ π, ∀ i ∈ R π, D.Eligible i (π i) d) :
    ENNReal.ofReal (B*((1-η)*r)) * (∑ π, g.total π * (R π).card) ≤
      (∑ π, g.total π * ENNReal.ofReal (S.card + r^2 * collisions π S)) +
      ENNReal.ofReal (Braid.tax b m j ε K B) * (∑ π, g.total π) +
      ENNReal.ofReal (B*K) * (∑ U ∈ (region b j).powerset, toll b 1 j p U *
        ∑ π, (if ∀ z ∈ U, F π z then g.total π else 0)) := by
  have hh := Braid.law he hk hb h.pay (g.symmetric r) (fun t ht => hc.loc ht d)
  rw [h.total_sum,Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  refine le_trans ?_ (hh.trans (add_le_add (add_le_add ?_ le_rfl)
    (mul_le_mul_right (h.lost F hp ht hs) _)))
  · rw [ENNReal.ofReal_mul hb,mul_assoc]
    apply mul_le_mul_right
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun π _ => le_trans ?_ (h.income π (hd π))
    rw [← mul_assoc,mul_comm _ (g.total π)]
  · exact Finset.sum_le_sum fun π _ => h.pairs π d (hc.marked π)

end Bulk.Route.Table
