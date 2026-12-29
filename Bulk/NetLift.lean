module

public import Bulk.NetBase
public import Bulk.BlockBranch

/-! # Passing a long cycle from an adopted subbox to a larger set of pins -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


variable {l K : ℕ} {u : ι → ℝ}

lemma debit_le (G : Network ι V b m) (R : Finset ι) (hu : ∀ i, u i ≤ 1) (z : Point) :
    debit G R u z ≤ 32 * (m:ℝ) := by
  have h : ∑ _i : Slot m, (1:ℝ) = 32*m := by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,slot_card]; push_cast;ring
  unfold debit
  split
  · rw [← h]
    refine Finset.sum_le_sum fun _ _ => ?_
    split <;> simp [hu]
  · positivity

lemma debit_mono (G : Network ι V b m) (h : R ⊆ T) (hu : ∀ i, 0 ≤ u i) (z : Point) :
    debit G R u z ≤ debit G T u z := by
  unfold debit
  split
  · refine Finset.sum_le_sum fun i _ => ?_
    by_cases he : G.label z i ∈ R
    · rw [ite_eq_left he,ite_eq_left (h he)]
    · rw [ite_eq_right he]; split <;> simp [hu]
  · exact le_rfl

def lossAt (G : Network ι V b m) (P : Finset ι) (j : ℕ) (x : Point)
    (k : ℕ) (z : Point) (π : Perm ι) :=
  FailAbove b G.primary (broken G P) (sites G j x) j k z π

def fine (q : ℝ) (k : ℕ) := 2 * q^(2^k : ℕ)

lemma Rare.fail (h : Rare G (sites G j x) p P) (hb : Budget b m a p q K)
    (k : ℕ) (z : Point) :
    chance G.weight (lossAt G P j x k z) ≤ fine q k :=
  (h.defects (fun _ he => site_primary he)).above G.unit hb.bpos
    (by have := hb.ppos;positivity) hb.fault hb.half _ _ _ _

lemma Rare.fail_sum (h : Rare G (sites G j x) p P) (hb : Budget b m a p q K)
    (d k : ℕ) (y : Point) :
    avg G.weight (fun π => (32*m:ℝ) *
      ∑ z ∈ descend b k y, mark (lossAt G P j x d z π)) ≤ fine q d * cap b m k := by
  rw [avg_left,avg_sum G.weight _ (fun z π => mark (lossAt G P j x d z π))]
  refine le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun z _ => h.fail hb d z) (by positivity)) ?_
  rw [Finset.sum_const,nsmul_eq_mul,cast_size,cap]
  exact le_of_eq (by ring)

lemma transfer_count (G : Network ι V b m) (h : T ⊆ P)
    (hy : y ∈ descend b l x) (hs : sites G k y ⊆ sites G (l+k) x)
    (π : Perm ι) (i : ι) :
    count π (pool G (active π T) k y) i ≤
      count π (pane G (active π P) (l+k) x k y) i +
      (32*m:ℝ) * ∑ z ∈ descend b k y, mark (lossAt G P (l+k) x k z π) := by
  let U := active π T
  let W := active π P
  have hw : U ⊆ W := active_mono π h
  rw [← full_pane G (active π T),count,count,← pane_debit,← pane_debit,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have hn : ∀ a, 0 ≤ hit π i a := fun _ => (hit_mem _ _ _).1
  have hl := mul_nonneg (by positivity : 0 ≤ 32*(m:ℝ)) (mark_nn (lossAt G P (l+k) x k z π))
  by_cases hz : z ∈ retained G U k y
  · rw [ite_eq_left hz]
    by_cases hz' : z ∈ retained G W (l+k) x
    · rw [ite_eq_left hz']
      exact (debit_mono _ hw hn z).trans (le_add_of_nonneg_right hl)
    · have he : lossAt G P (l+k) x k z π :=
        extend_or_fail π hy (hs (retained_sub G U k y hz)) (Finset.Subset.refl _)
          (retained_mono G hw k y hz) hz'
      rw [ite_eq_right hz',mark_true he,mul_one,zero_add]
      exact debit_le G U (fun _ => (hit_mem _ _ _).2) z
  · rw [ite_eq_right hz]
    exact add_nonneg (by split <;> first | exact debit_nn G W hn z | exact le_rfl) hl

end Bulk.Net
