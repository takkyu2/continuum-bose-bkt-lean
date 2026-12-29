module

public import Bulk.EmpiricalJoint

/-! # Local mass carried by cycles up to a given length -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shore
open MeasureTheory Finset BoseGas2D.Gas
open BoseGas2D.Gas.Tag (sector relabel card_block)
open scoped ENNReal Nat
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {M : S → S → ℝ≥0∞} {E : S → S → ℝ} {f : S → ℝ} {a b t : ℝ} {B n i k : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def score (B : ℕ) (f : S → ℝ) (π : Perm ι) (x : ι) (w : ι → S) : ℝ :=
  if (orbit π x).card ≤ B then f (w x) else 0

def total (B : ℕ) (f : S → ℝ) (π : Perm ι) (w : ι → S) := ∑ x, score B f π x w

lemma score_map (e : ι ≃ κ) (π : Perm ι) (w : κ → S) (x : ι) :
    score B f (e.permCongr π) (e x) w = score B f π x (w ∘ e) := by
  rw [score,relabel,card_map]
  rfl

lemma total_map (e : ι ≃ κ) (π : Perm ι) (w : κ → S) :
    total B f (e.permCongr π) w = total B f π (w ∘ e) := by
  rw [total,← Equiv.sum_comp e]
  exact sum_congr rfl (fun x _ => score_map e π w x)

lemma score_meas (hf : Measurable f) (B : ℕ) (π : Perm ι) (x : ι) :
    Measurable (score B f π x) := by
  change Measurable fun w => score B f π x w
  by_cases h : (orbit π x).card ≤ B
  · simp only [score,h,↓reduceIte]
    exact hf.comp (measurable_pi_apply x)
  · simp only [score,h,↓reduceIte]
    exact measurable_const

lemma total_meas (hf : Measurable f) (B : ℕ) (π : Perm ι) : Measurable (total B f π) :=
  measurable_fun_sum _ fun x _ => score_meas hf B π x

lemma total_add [NeZero k] (hf : ∀ x, f x ≤ 1) (B : ℕ) (σ : Perm ι) (u : Fin k → S) (w : ι → S) :
    total B f (sumCongr (finRotate k) σ) (Sum.elim u w) ≤ k + total B f σ w := by
  have he (i : ι) : (orbit (sumCongr (finRotate k) σ) (Sum.inr i)).card =
      (orbit σ i).card := by
    have h := BoseGas2D.Gas.Tag.mapped (π:=σ) (σ:=sumCongr (finRotate k) σ)
      Function.Embedding.inr (fun _ => rfl) i
    exact (congrArg Finset.card h).trans (card_map _)
  unfold total
  rw [Fintype.sum_sum_type]
  simp only [score,card_block,he,Sum.elim_inr,Sum.elim_inl]
  apply add_le_add_left
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) (fun i _ => ?_)).trans_eq (by simp)
  split
  · exact hf _
  · exact zero_le_one

end Bulk.Shore
