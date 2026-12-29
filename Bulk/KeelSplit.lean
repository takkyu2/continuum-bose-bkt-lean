module

public import Bulk.DeckRest

/-! # Removing many forced legs and retaining the entire residual heat kernel -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Keel
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Deck
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] {n m j k r a : ℕ}
    {v : Space → ℝ≥0∞} {L T t s d : ℝ} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t}
    {e : Deck.Map (Fin n) k r} {P Q : Vec Space n}

def early (j : ℕ) (i : Fin a) : Fin (j+a) := ⟨i,by omega⟩

def late (a : ℕ) (i : Fin j) : Fin (j+a) := ⟨a+i.val,by omega⟩

lemma release (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (j a : ℕ)
    (P Q : Vec Space (j+a)) :
    (Half.heat hv hL ht (j+a)).1 P Q ≤
      (∏ i : Fin a, hop L t (P (early j i)) (Q (early j i))) *
        (Half.heat hv hL ht j).1 (P ∘ late a) (Q ∘ late a) := by
  induction a with
  | zero =>
    have he : late (j:=j) 0 = id := by ext i;simp [late]
    simp [he]
  | succ a ih =>
    have he : late (j:=j) (a+1) = Fin.succ ∘ late a := by
      ext i;simp [late];omega
    rw [he,Fin.prod_univ_succ,mul_assoc]
    exact le_trans (heat_drop hv hL ht P Q) (mul_le_mul_right (ih (drop P) (drop Q)) _)

def sequence (j a : ℕ) : Fin a ⊕ Fin j ≃ Fin (j+a) :=
  Equiv.ofBijective (Sum.elim (early j) (late a))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro (i|i) (l|l) <;> simp [early,late,Fin.ext_iff] <;> omega,by simp [add_comm]⟩)

lemma omit_rows (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (w : ι ⊕ Fin j ≃ Fin n) (P Q : Vec Space n) :
    (Half.heat hv hL ht n).1 P Q ≤
      (∏ i : ι, hop L t (P (w (.inl i))) (Q (w (.inl i)))) *
        (Half.heat hv hL ht j).1 (fun y => P (w (.inr y))) (fun y => Q (w (.inr y))) := by
  have hn' : n = j + Fintype.card ι := by
    simpa [add_comm] using (Fintype.card_congr w).symm
  subst n
  let f := Fintype.equivFin ι
  let g := (Equiv.sumCongr f.symm (Equiv.refl (Fin j))).trans w
  let σ := (sequence j (Fintype.card ι)).symm.trans g
  have he (i : Fin (Fintype.card ι)) : σ (early j i) = w (.inl (f.symm i)) :=
    congrArg g ((sequence j (Fintype.card ι)).symm_apply_apply (.inl i))
  have hl (i : Fin j) : σ (late (Fintype.card ι) i) = w (.inr i) :=
    congrArg g ((sequence j (Fintype.card ι)).symm_apply_apply (.inr i))
  have hh := release hv hL ht j (Fintype.card ι) (P ∘ σ) (Q ∘ σ)
  rw [heat_perm hv hL ht _ σ] at hh
  simp only [Function.comp_def,he,hl] at hh
  rw [← Equiv.prod_comp f.symm]
  exact hh

end Bulk.Keel
