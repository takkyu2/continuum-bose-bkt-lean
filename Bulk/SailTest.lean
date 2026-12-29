module

public import Bulk.SailCoin

/-! # Independent tests on disjoint sets of bits -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sail
open Finset Wire Classical
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m k r s t : ℕ}
    {π τ σ : Perm ι} {i l j : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}

lemma law (ha : 0 ≤ α) (ha' : α ≤ 1) : UnitLaw (markWeight α (ι:=ι)) := by
  refine ⟨Marks.markWeight_nonneg ha ha',?_⟩
  simpa using Marks.sum_markWeight_mul_prod α (fun _ : ι => (1:ℝ))

def Reads (S : Finset ι) (F : Finset ι → ℝ) :=
  ∀ U V, (∀ i ∈ S, i ∈ U ↔ i ∈ V) → F U = F V

lemma independent {F G : Finset ι → ℝ} (h : UnitLaw (markWeight α (ι:=ι)))
    (hF : Reads S F) (hG : Reads U G) (hd : Disjoint S U) :
    avg (markWeight α) (fun W => F W * G W) = avg (markWeight α) F * avg (markWeight α) G := by
  have he (V W : Finset ι) : F (splice S V W) * G (splice S V W) = F V * G W := by
    rw [hF _ V (fun i hi => splice_in hi),
      hG _ W (fun i hi => splice_out (Finset.disjoint_right.mp hd hi))]
  have hh := resample S α (fun V _ => F V * G V)
  simp only [he,avg_left,avg_right,h.const] at hh
  exact hh.symm

lemma no_bit (α : ℝ) (S : Finset ι) :
    chance (markWeight α) (fun W => ∀ i ∈ S, i ∉ W) = (1-α)^S.card := by
  let f := fun i => if i ∈ S then (0:ℝ) else 1
  have hf (U : Finset ι) : mark (∀ i ∈ S, i ∉ U) = ∏ i ∈ U, f i := by
    by_cases h : ∀ i ∈ S, i ∉ U
    · rw [mark_true h];exact (prod_eq_one (fun i hi => ite_eq_right (fun hs => h i hs hi))).symm
    rw [mark_false h]
    push Not at h
    obtain ⟨i,hi,hj⟩ := h
    exact (prod_eq_zero hj (ite_eq_left hi : f i = 0)).symm
  have he (i : ι) : α * f i + (1-α) = if i ∈ S then 1-α else 1 := by
    unfold f;split <;> ring
  simp only [chance,avg,hf,Marks.sum_markWeight_mul_prod,he,← prod_filter]
  simp

end Bulk.Sail
