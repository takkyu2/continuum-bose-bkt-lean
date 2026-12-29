module

public import Bulk.KeelArray

/-! # Integrating a forced string against an arbitrary endpoint test -/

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
variable {M : Space → Space → ℝ≥0∞} {g : Space → ℝ≥0∞} {F : Space → Space → Prop}
    {J : Vec Space (r+m) → ℝ≥0∞}

def string (L t : ℝ) (M : Space → Space → ℝ≥0∞) (z : Space) (X : Vec Space (j+1)) :=
  M (X 0) z * LoopBounds.arc L t t z X

lemma string_meas (hM : Measurable (Function.uncurry M)) (L t : ℝ) (z : Space) (j : ℕ) :
    Measurable (string (j:=j) L t M z) :=
  (hM.comp (f:=fun X : Vec Space (j+1) => (X 0,z)) (by fun_prop)).mul
    (measurable_arc _ _ _ measurable_const measurable_id)

def marginal (L t : ℝ) (M : Space → Space → ℝ≥0∞) (z : Space) :=
  ∫⁻ x, M x z * hop L t x z ∂box L

lemma string_int (hL : 0 < L) (ht : 0 < t) (hM : Measurable (Function.uncurry M))
    (z : Space) (j : ℕ) :
    (∫⁻ X, string (j:=j) L t M z X ∂Measure.pi fun _ => box L) =
      marginal L ((j+1:ℕ)*t) M z := by
  rw [Unfold.lintegral_pi_cons _ (string_meas hM L t z j)]
  unfold marginal
  refine lintegral_congr fun x => ?_
  simp only [string,Fin.cons_zero]
  rw [lintegral_const_mul _ (by fun_prop),lintegral_arc_cons hL ht ht]
  push_cast
  rw [add_mul,one_mul]

lemma snoc_string (L t : ℝ) (M : Space → Space → ℝ≥0∞) (X : Vec Space (j+2)) :
    M (X 0) (X (Fin.last _)) * LoopBounds.inner L t X =
      string L t M (X (Fin.last _)) (fun i : Fin (j+1) => X i.castSucc) := by
  rw [string,LoopBounds.arc,LoopBounds.inner,LoopBounds.inner,Fin.prod_univ_castSucc]
  rfl

lemma reversed (L t : ℝ) (X : Vec Space (k+1)) :
    LoopBounds.inner L t (X ∘ Fin.revPerm) = LoopBounds.inner L t X := by
  rw [LoopBounds.inner,LoopBounds.inner,← Equiv.prod_comp Fin.revPerm]
  refine prod_congr rfl fun i _ => ?_
  simp only [Function.comp_apply,Fin.revPerm_apply,Fin.rev_succ,Fin.rev_castSucc,Fin.rev_rev,hop]
  rw [← pheat_neg L t,neg_sub]

end Bulk.Keel
