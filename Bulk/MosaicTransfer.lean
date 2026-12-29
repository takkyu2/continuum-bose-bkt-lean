module

public import Bulk.MosaicQuota

/-! # Transport the optimal score from a smaller set of pins -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net
open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m j k K l J d : ℕ}
    {G : Network ι V b m} {P R T : Finset ι} {x y z : Point} {a p q ε η : ℝ}

namespace Panel

variable (U : Panel ι)

lemma transfer_test (G : Network ι V b m) (h : T ⊆ P)
    (hy : y ∈ descend b l x) (hs : sites G k y ⊆ sites G (l+k) x)
    (π : Perm ι) (A : Finset ι) :
    U.sum π (pool G (active π T) k y) A ≤
      U.sum π (pane G (active π P) (l+k) x k y) A +
      (32*m:ℝ) * ∑ z ∈ descend b k y, mark (lossAt G P (l+k) x k z π) := by
  let W₀ := active π T
  let W := active π P
  have hw : W₀ ⊆ W := active_mono π h
  rw [← full_pane G (active π T),sum,sum,← pane_debit,← pane_debit,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have hn : ∀ a, 0 ≤ U.pay π A a := fun _ => U.nn _ _ _
  have hl := mul_nonneg (by positivity : 0 ≤ 32*(m:ℝ)) (mark_nn (lossAt G P (l+k) x k z π))
  by_cases hz : z ∈ retained G W₀ k y
  · rw [ite_eq_left hz]
    by_cases hz' : z ∈ retained G W (l+k) x
    · rw [ite_eq_left hz']
      exact (debit_mono _ hw hn z).trans (le_add_of_nonneg_right hl)
    · have he : lossAt G P (l+k) x k z π :=
        extend_or_fail π hy (hs (retained_sub G W₀ k y hz)) (Finset.Subset.refl _)
          (retained_mono G hw k y hz) hz'
      rw [ite_eq_right hz',mark_true he,mul_one,zero_add]
      exact debit_le G W₀ (U.le π A) z
  · rw [ite_eq_right hz]
    exact add_nonneg (by split <;> first | exact debit_nn G W hn z | exact le_rfl) hl

lemma transfer (h : Rare G (sites G (l+k) x) p P) (hb : Budget b m a p q K)
    (he : 0 ≤ ε) (hs : Scale b m a P.card k ε) (ht : T ⊆ P)
    (hy : y ∈ descend b l x) (hc : sites G k y ⊆ sites G (l+k) x) :
    U.value G T k y ≤ U.quota G P (l+k) x k y +
      (sliceError (l+k) ε + fine q k) * cap b m k := by
  have hm (π : Perm ι) : U.score π (pool G (active π T) k y) ≤
      U.score π (pane G (active π P) (l+k) x k y) +
        32*(m:ℝ) * ∑ z ∈ descend b k y, mark (lossAt G P (l+k) x k z π) :=
    (U.transfer_test G ht hy hc π (U.best π _)).trans (add_le_add (U.ge _ _ _) le_rfl)
  refine (G.unit.mono hm).trans ?_
  rw [avg_add,add_mul,← add_assoc]
  exact add_le_add (U.compare_score G hb.wide he (by omega) hs x y) (h.fail_sum hb _ _ _)


end Panel
end Bulk.Net
