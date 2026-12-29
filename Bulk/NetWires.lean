module

public import Bulk.NetPack

/-! # Disjoint collections of labelled active outputs -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


def debit (G : Network ι V b m) (R : Finset ι) (u : ι → ℝ) (x : Point) :=
  if G.primary 0 x then ∑ i, if G.label x i ∈ R then u (G.label x i) else 0 else 0

def labels (G : Network ι V b m) (S : Finset Point) :=
  Finset.univ.image fun p : S × Slot m => G.label p.1.val p.2

def wires (G : Network ι V b m) (R : Finset ι) (S : Finset Point) := labels G S ∩ R

lemma labels_mem {i : ι} :
    i ∈ labels G S ↔ ∃ z ∈ S, ∃ p, G.label z p = i := by
  simp [labels]

lemma labels_mono (G : Network ι V b m) (hs : A ⊆ S) : labels G A ⊆ labels G S := by
  intro i hi
  obtain ⟨z,hz,h⟩ := labels_mem.mp hi
  exact labels_mem.mpr ⟨z,hs hz,h⟩

lemma labels_card (hs : ∀ z ∈ S, G.primary 0 z) : (labels G S).card = S.card * (32*m) := by
  rw [labels,Finset.card_image_of_injective _ (label_inj hs)]
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_coe,slot_card]

lemma debit_nn (G : Network ι V b m) (R : Finset ι) {u : ι → ℝ}
    (hn : ∀ i, 0 ≤ u i) (x : Point) : 0 ≤ debit G R u x := by
  unfold debit
  split
  · exact Finset.sum_nonneg fun _ _ => by split <;> simp [hn]
  · exact le_rfl

lemma debit_sum (hs : ∀ z ∈ S, G.primary 0 z) (R : Finset ι) (u : ι → ℝ) :
    ∑ z ∈ S, debit G R u z = ∑ i ∈ wires G R S, u i := by
  rw [wires,← Finset.filter_mem_eq_inter,Finset.sum_filter,labels,
    Finset.sum_image (label_inj hs).injOn,Fintype.sum_prod_type,
    ← Finset.sum_coe_sort S (debit G R u)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [debit,hs _ z.property]

lemma debit_bound (G : Network ι V b m) (R : Finset ι) {u : ι → ℝ}
    (hn : ∀ i, 0 ≤ u i) (S : Finset Point) :
    ∑ z ∈ S, debit G R u z ≤ ∑ i ∈ R, u i := by
  let A := S.filter fun z => G.primary 0 z
  have hs (z) (hz : z ∈ A) : G.primary 0 z := (Finset.mem_filter.mp hz).2
  have h : ∑ z ∈ S, debit G R u z = ∑ z ∈ A, debit G R u z := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro z hz hz'
    have he : ¬G.primary 0 z := fun h => hz' (Finset.mem_filter.mpr ⟨hz,h⟩)
    simp [debit,he]
  rw [h,debit_sum hs]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => hn _)

end Bulk.Net
