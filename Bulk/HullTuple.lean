module

public import Bulk.KeelBound

/-! # Counting ordered distinct endpoint positions under the symmetric heat trace -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Hull
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] {n m j k r a : ℕ}
    {v : Space → ℝ≥0∞} {L T t s d : ℝ} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t}
    {e : Deck.Map (Fin n) k r} {hn : n = r*(k+1)+m} {P Q : Vec Space n}
open BoseGas2D.Gas (lintegral_comp_relabel lintegral_sum_type)
variable {M : Space → Space → ℝ≥0∞} {g : Space → ℝ≥0∞} {F : Space → Space → Prop}
    {J : Vec Space (r+m) → ℝ≥0∞}
open Keel Basin Current Lagoon
variable {f : Space → ℝ} {α B A c u b x R ε η C H : ℝ} {K V U W : ℝ≥0∞} {hT : 0 < T}

def product (g : Space → ℝ≥0∞) (h : Fin r ↪ Fin n) (P : Vec Space n) :=
  ∏ i, g (P (h i))

def tuples (g : Space → ℝ≥0∞) (r : ℕ) (P : Vec Space n) :=
  ∑ h : Fin r ↪ Fin n, product g h P

lemma tuples_le (g : Space → ℝ≥0∞) (r : ℕ) (P : Vec Space n) :
    tuples g r P ≤ (∑ i, g (P i))^r := by
  let f : (Fin r ↪ Fin n) ↪ (Fin r → Fin n) := ⟨fun h => h,fun _ _ he => DFunLike.coe_injective he⟩
  have hh := sum_le_sum_of_subset (f:=fun w => ∏ i : Fin r, g (P (w i))) (subset_univ (univ.map f))
  rw [sum_map,← Fintype.prod_sum (fun _ : Fin r => fun i => g (P i))] at hh
  simp only [prod_const,card_univ,Fintype.card_fin] at hh
  exact hh

lemma permute (h : Fin r ↪ Fin (r+m)) :
    ∃ σ : Perm (Fin (r+m)), ∀ i, σ (left r m i) = h i := by
  let w := Deck.complete h (m:=m) (by simp)
  refine ⟨finSumFinEquiv.symm.trans w,fun i => ?_⟩
  rw [Equiv.trans_apply]
  change w (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma integral (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (g : Space → ℝ≥0∞) (h : Fin r ↪ Fin (r+m)) :
    (∫⁻ P, product g h P * Keel.diag v L t P ∂Measure.pi fun _ => box L) =
      project L g r m (Keel.diag v L t) := by
  obtain ⟨σ,hσ⟩ := permute h
  conv_rhs => rw [Keel.project,← lintegral_comp_relabel σ]
  refine lintegral_congr fun P => ?_
  unfold Keel.diag
  rw [Surf.symmetric hv hL ht σ]
  simp only [Function.comp_apply,hσ,product]

end Bulk.Hull
