module

public import Bulk.BlockChoice

/-! # Extracting a separated set from an adopted or discarded box -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



open Classical

variable {b j : ℕ} {M : Mask} {x : Point} {F : Point → Prop}

lemma Thick.sample (ht : Thick b M) (hb : 24 ≤ b) (hx : M j x) :
    ∃ S, Sample b j x S ∧ S ⊆ leaves b M j x := by
  induction j generalizing x with
  | zero => exact ⟨{x},sample_zero b x,by simp [hx]⟩
  | succ j ih =>
    have h := ht.many hx
    have hh : 1 < ((Node b x).filter (fun y => M j y)).card := by
      have : 24^3 ≤ b^3 := Nat.pow_le_pow_left hb _
      omega
    obtain ⟨y,hy,z,hz,hne⟩ := Finset.one_lt_card.mp hh
    obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
    obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
    obtain ⟨S,hs,hs'⟩ := ih hy'
    obtain ⟨T,ht,ht'⟩ := ih hz'
    exact ⟨S ∪ T,hs.next ht hy hz hne,leaf_union hx hy hz hs' ht'⟩

lemma discarded (hx : M j x) (h : ¬prune b M F j x) :
    ∃ S, Sample b j x S ∧ S ⊆ leaves b M j x ∧ ∀ z ∈ S, F z := by
  induction j generalizing x with
  | zero =>
    exact ⟨{x},sample_zero b x,by simp [hx],by simp_all⟩
  | succ j ih =>
    have h' := not_le.mp (mt (fun v => (prune_succ b M F j x).mpr ⟨hx,v⟩) h)
    obtain ⟨y,hy,z,hz,hne⟩ := Finset.one_lt_card.mp h'
    obtain ⟨hy,hy',hy''⟩ := Finset.mem_filter.mp hy
    obtain ⟨hz,hz',hz''⟩ := Finset.mem_filter.mp hz
    obtain ⟨S,hs,hs',fs⟩ := ih hy' hy''
    obtain ⟨T,ht,ht',ft⟩ := ih hz' hz''
    exact ⟨S ∪ T,hs.next ht hy hz hne,leaf_union hx hy hz hs' ht',
      fun q hq => (Finset.mem_union.mp hq).elim (fs q) (ft q)⟩

end Bulk.Block
