module

public import Bulk.PillarMass

/-! # Counting full boxes using total primary loss below the comparison scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net

open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T B : Finset ι} {x y : Point} {j k l K F r : ℕ}
    {S A C : Finset Point} {p q a w : ℝ} {φ : V → ℝ}

def scar (b : ℕ) (M : Mask) (j : ℕ) (x : Point) :=
  vol b j - (leaves b M j x).card

lemma scar_nn (b : ℕ) (M : Mask) (j : ℕ) (x : Point) : 0 ≤ scar b M j x := by
  rw [scar,sub_nonneg,← cast_size b j x]
  exact_mod_cast Finset.card_le_card (leaves_in _ _ _ _)

def drain (b : ℕ) (M : Mask) (l j : ℕ) :=
  ∑ x ∈ descend b l 0, scar b M j x

lemma quorum (hb : 1 ≤ b) (hc : Hub G j l C w)
    (hd : 64 * drain b G.primary l j ≤ vol b (l+j)) :
    ∃ A ⊆ C, (∀ z ∈ A, rich G j z) ∧ vol b l ≤ 2 * A.card := by
  let A := C.filter (rich G j)
  refine ⟨A,Finset.filter_subset _ _,fun _ hz => (Finset.mem_filter.mp hz).2,?_⟩
  have h1 : (C.card:ℝ)*vol b j ≤ (A.card:ℝ)*vol b j + 8 * drain b G.primary l j := by
    have hu := size_pos hb j
    have h2 : (∑ z ∈ C, vol b j) ≤
        ∑ z ∈ C, ((if rich G j z then vol b j else 0) + 8 * scar b G.primary j z) := by
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hr : rich G j z
      · rw [ite_eq_left hr]
        linarith [scar_nn b G.primary j z]
      rw [ite_eq_right hr]
      unfold rich sites at hr
      unfold scar
      linarith
    rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,
      ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at h2
    exact h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hc.1 (fun z _ _ => scar_nn _ _ _ z)) (by norm_num)))
  have h2 : 63 * vol b l ≤ 64 * C.card := by
    rw [← cast_size b l 0]
    exact_mod_cast hc.2.1
  rw [size_add] at hd
  have hv := size_pos hb j
  apply (mul_le_mul_iff_left₀ hv).mp
  linarith only [h1,hd,mul_le_mul_of_nonneg_right h2 hv.le,
    (mul_pos (size_pos hb l) hv).le]

lemma across (G : Network ι V b m) (P : Finset ι) (j l : ℕ) (x : Point)
    (ha : A ⊆ descend b l 0) :
    ∑ y ∈ A, reach G P j x y ≤ avg G.weight (fun π => peak G π Finset.univ) := by
  unfold reach
  rw [← avg_sum G.weight A (fun y π => count π (pool G (active π P) j y) (leader G P j x π))]
  refine G.unit.mono fun π => ?_
  let R := active π P
  let i := leader G P j x π
  have hn := fun z => (hit_mem π i z).1
  refine le_trans ?_ ((debit_bound G R hn (descend b (l+j) 0)).trans
    ((count_mono π (Finset.subset_univ R) i).trans (peak_ge _ _ _ _)))
  rw [sum_split]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg ha
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => debit_nn G R hn _))
  refine Finset.sum_le_sum fun y _ => ?_
  unfold count pool
  rw [← debit_sum (fun _ h => kept_primary h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (leaves_in _ _ _ _)
    fun _ _ _ => debit_nn G R hn _

end Bulk.Net
