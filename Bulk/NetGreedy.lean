module

public import Bulk.NetCoverage

/-! # A greedy choice of pins before the random routing -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


variable {η : ℝ} {N D : ℕ}

theorem greedy (G : Network ι V b m) (B : Finset ι) (j : ℕ) (x : Point)
    (hN : 0 < N) (hη : 1 ≤ N*η) (D : ℕ) :
    ∃ P : Finset ι, B ⊆ P ∧ P.card ≤ B.card + N * D ∧ ∀ T : Finset ι, T.card ≤ D →
      coverage G (P ∪ T) j x - coverage G P j x ≤ η * cap b m j := by
  by_contra! he
  have hh (i : ℕ) (hi : i ≤ N) :
      ∃ P : Finset ι, B ⊆ P ∧ P.card ≤ B.card + i*D ∧
        i * (η * cap b m j) ≤ coverage G P j x ∧
        (0 < i → i * (η * cap b m j) < coverage G P j x) := by
    induction i with
    | zero => exact ⟨B,Finset.Subset.refl _,by simp,by simpa using (coverage_bounds G B j x).1,by simp⟩
    | succ i ih =>
      obtain ⟨P,hp,hc,hv,_⟩ := ih (by omega)
      obtain ⟨T,ht,hs⟩ := he P hp (hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
      have hl : ((i+1:ℕ):ℝ) * (η * cap b m j) < coverage G (P ∪ T) j x := by
        push_cast;linarith
      refine ⟨P ∪ T,hp.trans Finset.subset_union_left,?_,hl.le,fun _ => hl⟩
      rw [Nat.succ_mul,← add_assoc]
      exact (Finset.card_union_le _ _).trans (add_le_add hc ht)
  obtain ⟨P,_,_,_,hh⟩ := hh N le_rfl
  have h1 := (coverage_bounds G P j x)
  have h2 := le_mul_of_one_le_left (h1.1.trans h1.2) hη
  rw [mul_assoc] at h2
  exact (not_lt_of_ge (h1.2.trans h2)) (hh hN)

end Bulk.Net
