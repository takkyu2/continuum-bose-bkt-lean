module

public import Bulk.KeelParts

/-! # Factorization over a rectangular array with independent rows -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Keel
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] {n m j k r a : ℕ}
    {v : Space → ℝ≥0∞} {L T t s d : ℝ} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t}
    {e : Deck.Map (Fin n) k r} {hn : n = r*(k+1)+m} {P Q : Vec Space n}

open BoseGas2D.Gas (lintegral_comp_relabel lintegral_sum_type)

def oneRow (r : ℕ) (ι : Type) : ι ⊕ (Fin r × ι) ≃ (Fin (r+1) × ι) where
  toFun
    | .inl u => (0,u)
    | .inr (i,u) => (i.succ,u)
  invFun p := Fin.cases (.inl p.2) (fun i => .inr (i,p.2)) p.1
  left_inv := by rintro (u|⟨i,u⟩) <;> simp
  right_inv := by
    rintro ⟨i,u⟩
    cases i using Fin.cases <;> simp

variable {S : Type} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]

lemma decompose {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (w : A ⊕ B ≃ C) {f : (C → S) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ P, f P ∂Measure.pi fun _ => ν) =
      ∫⁻ Y, ∫⁻ X, f (Sum.elim X Y ∘ w.symm)
        ∂Measure.pi (fun _ => ν) ∂Measure.pi fun _ => ν := by
  rw [← lintegral_comp_relabel w.symm]
  exact lintegral_sum_type (hf.comp (by fun_prop))

lemma array (F : Fin r → (ι → S) → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    (∫⁻ P : Fin r × ι → S, ∏ i, F i (fun j => P (i,j)) ∂Measure.pi fun _ => ν) =
      ∏ i, ∫⁻ X, F i X ∂Measure.pi fun _ => ν := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hm : Measurable (fun P : Fin (r+1) × ι → S => ∏ i, F i (fun j => P (i,j))) :=
      Finset.measurable_prod _ fun i _ => (hF i).comp (by fun_prop)
    rw [decompose (oneRow r ι) hm]
    conv_rhs => rw [Fin.prod_univ_succ]
    have he (X : ι → S) (Y : Fin r × ι → S) :
        (∏ i : Fin (r+1), F i (fun j => (Sum.elim X Y ∘ (oneRow r ι).symm) (i,j))) =
          F 0 X * ∏ i : Fin r, F i.succ (fun j => Y (i,j)) := by
      rw [Fin.prod_univ_succ]
      simp [oneRow]
    simp_rw [he,lintegral_mul_const _ (hF 0)]
    rw [lintegral_const_mul _ (Finset.measurable_prod _ (fun i _ =>
      (hF i.succ).comp (by fun_prop))),ih _ (fun i => hF i.succ)]

end Bulk.Keel
