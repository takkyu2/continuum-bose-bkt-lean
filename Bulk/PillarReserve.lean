module

public import Bulk.PillarReturn

/-! # Uniform bound on missing labels under arbitrary additional pinning -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net

open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T B : Finset ι} {x y : Point} {j k l K F r : ℕ}
    {S A C : Finset Point} {p q a w : ℝ} {φ : V → ℝ}

theorem Guard.bootstrap (hg : Guard b m K j l F a p q w) (hc : Hub G j l C w)
    (hx : x ∈ C) (ha : Anchor G j x K A B)
    (hB : B ⊆ E) : reserveAll G j C p E := by
  induction hnum : (Eᶜ).card using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    intro y hy S hs hS r _ hr T ht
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
      exact hg.upgrade hc hx hy ha hB hd hs hS hr ht (ih _ hh (hB.trans hlt.1) rfl)
    · rw [avoid_chance,impossible _ (p := fun π => Disjoint T (active π E))
        (fun π h => hd (Disjoint.mono (pins_active π E) (Finset.Subset.refl T) h.symm))]
      exact pow_nonneg hg.budget.ppos.le _



theorem Guard.reserve (hg : Guard b m K j l F a p q w) (hc : Hub G j l C w)
    (hx : x ∈ C) :
    ∃ B : Finset ι, B.card = K * 2^j ∧
      ∀ E, B ⊆ E → reserveAll G j C p E := by
  obtain ⟨A,B,ha⟩ := hg.budget.choose G (hc.2.2.1 x hx)
  exact ⟨B,ha.card,fun _ => hg.bootstrap hc hx ha⟩

end Bulk.Net
