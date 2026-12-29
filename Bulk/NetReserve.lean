module

public import Bulk.NetResponse

/-! # Closing the induction in the number of unmarked edges -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


variable {K : ℕ} {B : Finset ι}

theorem Budget.bootstrap (hb : Budget b m a p q K) (ha : Anchor G j x K A B)
    (hB : B ⊆ E) : Rare G (sites G j x) p E := by
  induction hnum : (Eᶜ).card using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    intro S hs hS r _ hr T ht
    by_cases hT : T = ∅
    · rw [hT,Finset.card_empty,pow_zero,avoid_chance]
      exact G.unit.chance_le _
    by_cases hd : Disjoint E T
    · have hlt : E ⊂ E ∪ T := by
        refine ⟨Finset.subset_union_left,fun hh => ?_⟩
        obtain ⟨t,ht⟩ := Finset.nonempty_iff_ne_empty.mpr hT
        exact Finset.disjoint_left.mp hd (hh (Finset.mem_union_right _ ht)) ht
      have hh : (E ∪ T)ᶜ.card < n := by
        rw [← hnum]
        rw [Finset.card_compl,Finset.card_compl]
        have := Finset.card_lt_card hlt
        have := Finset.card_le_univ (E ∪ T)
        omega
      exact hb.upgrade ha hB hd hs hS hr ht (ih _ hh (hB.trans hlt.1) rfl)
    · rw [avoid_chance,impossible _ (p := fun π => Disjoint T (active π E))
        (fun π h => hd (Disjoint.mono (pins_active π E) (Finset.Subset.refl T) h.symm))]
      exact pow_nonneg hb.ppos.le _

theorem Budget.reserve (hb : Budget b m a p q K) (G : Network ι V b m)
    (j : ℕ) (x : Point) :
    ∃ B : Finset ι, B.card ≤ K * 2^j ∧
      ∀ E, B ⊆ E → Rare G (sites G j x) p E := by
  by_cases hx : G.primary j x
  · obtain ⟨A,B,ha⟩ := hb.choose G hx
    exact ⟨B,ha.card.le,fun _ => hb.bootstrap ha⟩
  · have hz : sites G j x = ∅ := leaves_off b hx
    refine ⟨∅,by simp,?_⟩
    intro E _ S hs _ r _ _ T ht
    have hS := Finset.subset_empty.mp (hz ▸ hs)
    rw [ht.card,hS,Finset.card_empty,mul_zero,pow_zero,avoid_chance]
    exact G.unit.chance_le _

end Bulk.Net
