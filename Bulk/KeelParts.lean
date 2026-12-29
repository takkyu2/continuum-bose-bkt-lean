module

public import Bulk.KeelSplit

/-! # The joint endpoint matrix for several disjoint segments -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Keel
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Deck
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] {n m j k r a : ℕ}
    {v : Space → ℝ≥0∞} {L T t s d : ℝ} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t}
    {e : Deck.Map (Fin n) k r} {hn : n = r*(k+1)+m} {P Q : Vec Space n}

def endVec (A : Rows k r m ≃ Fin n) (P : Vec Space n) : Vec Space (r+m) :=
  fun l => P (A (.inr (finSumFinEquiv.symm l)))

def links (L t : ℝ) (e : Deck.Map (Fin n) k r) (P : Vec Space n) :=
  ∏ i : Fin r, ∏ u : Fin k, hop L t (P (e (i,u.castSucc))) (P (e (i,u.succ)))

lemma drop_chains (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (e : Deck.Map (Fin n) k r) (hn : n = r*(k+1)+m) (σ : Perm (Back r m)) (P : Vec Space n) :
    (Half.heat hv hL ht n).1 P (P ∘ Deck.join e hn σ) ≤ links L t e P *
      (Half.heat hv hL ht (r+m)).1 (endVec (source e hn) P)
        (endVec (sink e hn) P ∘ finSumFinEquiv.permCongr σ) := by
  let w : Front k r ⊕ Fin (r+m) ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans (source e hn)
  have hh := omit_rows hv hL ht w P (P ∘ Deck.join e hn σ)
  have he (i : Fin (r+m)) :
      P (Deck.join e hn σ (w (.inr i))) = (endVec (sink e hn) P ∘ finSumFinEquiv.permCongr σ) i := by
    simp [w,join_right,endVec,Equiv.permCongr_apply]
  have hi (i : Front k r) :
      (P ∘ Deck.join e hn σ) (w (.inl i)) = P (sink e hn (.inl i)) :=
    congrArg P (join_left _ _)
  refine hh.trans_eq ?_
  simp only [hi,Function.comp_apply,he]
  rw [Fintype.prod_prod_type]
  rfl

lemma sum_heat (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (e : Deck.Map (Fin n) k r) (hn : n = r*(k+1)+m) (P : Vec Space n) :
    ∑ ρ : Perm (Fin n), flag (Follows e ρ) * (Half.heat hv hL ht n).1 P (P ∘ ρ) ≤
      links L t e P * symHeat v L t (endVec (source e hn) P) (endVec (sink e hn) P) := by
  refine (sum_follows e hn (fun ρ => (Half.heat hv hL ht n).1 P (P ∘ ρ))).trans ?_
  refine le_trans (sum_le_sum (fun σ _ => drop_chains hv hL ht e hn σ P)) ?_
  rw [← Finset.mul_sum,← heat_bose hv hL ht,← Equiv.sum_comp (finSumFinEquiv : Back r m ≃ Fin (r+m)).permCongr]

end Bulk.Keel
