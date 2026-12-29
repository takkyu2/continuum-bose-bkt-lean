module

public import Bulk.NetLift

/-! # Recovering a retained branch when every coloured label is old -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


variable {d : ℕ} {z : Point} {π : Perm ι}

lemma recover (h : tree G T k y)
    (h' : ∀ z ∈ retained G T k y, ∀ v, G.label z v ∈ T → G.label z v ∈ R) :
    tree G R k y := by
  induction k generalizing y with
  | zero =>
    refine ⟨h.1,fun hh => h.2 ?_⟩
    have he : y ∈ retained G T 0 y := by simp [retained,h]
    intro g
    refine (hh g).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,mt (h' y he _) (Finset.mem_filter.mp hi).2⟩
  | succ k ih =>
    refine ⟨h.1,le_trans (Finset.card_le_card ?_) h.2⟩
    intro u hu
    obtain ⟨hu,h1,h2⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hu,h1,fun h3 => h2 (ih h3 fun z hz => h' z (leaf_down h hu hz))⟩

lemma recover_loss (hz : z ∈ retained G T j x) (hy : z ∈ descend b d y)
    (ho : pane G T j x d y ⊆ active π P) (hn : z ∉ retained G (active π P) j x) :
    lossAt G P j x d z π := by
  obtain ⟨i,hi,u,hu,h1,h2,h3⟩ := leaf_missing (F := broken G P) π (retained_sub G T j x hz)
    (Finset.Subset.refl _) hn
  have hh := (Finset.mem_Icc.mp hi).2
  rcases le_total d i with hd|hd
  · exact ⟨i,Finset.mem_Icc.mpr ⟨hd,hh⟩,u,hu,h1,h2,h3⟩
  have h4 := intersect_branch hh hu hz
  exfalso
  apply h3
  refine recover (leaves_mem h4.1) fun w hw v hv => ?_
  have hw' := small_ancestor hd hy hu _ (leaves_in _ _ _ _ hw)
  exact ho (Finset.mem_inter.mpr ⟨labels_mem.mpr ⟨w,room_mem.mpr ⟨h4.2 hw,hw'⟩,v,rfl⟩,hv⟩)

lemma debit_recover (hz : z ∈ retained G T j x) (hy : z ∈ descend b d y)
    (ho : pane G T j x d y ⊆ R) :
    debit G T (fun _ => 1) z ≤ debit G R (fun _ => 1) z := by
  unfold debit
  rw [ite_eq_left (kept_primary hz),ite_eq_left (kept_primary hz)]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : G.label z i ∈ T
  · have hh := ho (Finset.mem_inter.mpr ⟨labels_mem.mpr ⟨z,room_mem.mpr ⟨hz,hy⟩,i,rfl⟩,h⟩)
    simp [h,hh]
  · rw [ite_eq_right h];split <;> norm_num

end Bulk.Net
