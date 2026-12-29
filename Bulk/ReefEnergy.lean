module

public import Bulk.BayUniform

/-! # Repulsion left after removing a set of labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S U : Finset (Fin n)} {i l : Fin n}

def retained (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (S : Finset (Fin n))
    (P : Vec Space n) :=
  (2:ℝ)⁻¹ * ∑ i, ∑ l, if i ∈ S ∨ l ∈ S then 0 else link v L m P i l

lemma retained_empty (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (P : Vec Space n) :
    retained v L m ∅ P = energy v L m P := by simp [retained,link,energy]

lemma retained_mono (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (P : Vec Space n) (h : S ⊆ U) :
    retained v L m U P ≤ retained v L m S P := by
  unfold retained
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun l _ => ?_) (by norm_num)
  by_cases h₁ : i ∈ S ∨ l ∈ S
  · simp [h₁,h₁.imp (fun hi => h hi) (fun hl => h hl)]
  rw [if_neg h₁]
  split
  · exact link_nonneg _ _ _ _ _ _
  · exact le_rfl

lemma retained_nonneg (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (S : Finset (Fin n)) (P : Vec Space n) :
    0 ≤ retained v L m S P := by
  unfold retained
  refine mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun l _ => ?_)
  split
  · exact le_rfl
  · exact link_nonneg _ _ _ _ _ _

lemma retained_meas (hv : IsRepulsive v) (L : ℝ) (m : ℕ) (S : Finset (Fin n)) :
    Measurable (retained v L m S) := by
  unfold retained
  apply Measurable.const_mul
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun l _ => ?_
  have := hv.measurable
  unfold link
  split_ifs <;> fun_prop

lemma retained_bound (v : Space → ℝ≥0∞) (L : ℝ) (m n : ℕ) :
    ∃ B, ∀ (S : Finset (Fin n)) P, |retained v L m S P| ≤ B := by
  obtain ⟨B,hB⟩ := exists_energy_le (ι:=Fin n) v L m
  refine ⟨B,fun S P => ?_⟩
  rw [abs_of_nonneg (retained_nonneg _ _ _ _ _)]
  refine (retained_mono v L m P (empty_subset S)).trans ?_
  rw [retained_empty]
  exact (le_abs_self _).trans (hB P)

lemma retained_rel (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (S : Finset (Fin n)) (P : Vec Space n)
    (σ : Perm (Fin n)) :
    retained v L m (S.image σ) P = retained v L m S (P ∘ σ) := by
  unfold retained
  congr 1
  symm
  refine Fintype.sum_equiv σ _ _ fun i => Fintype.sum_equiv σ _ _ fun l => ?_
  simp [link,mem_image,σ.injective.eq_iff]

def lower (S : Finset (Fin (n+1))) := univ.filter fun i : Fin n => i.succ ∈ S

@[simp] lemma lower_mem (S : Finset (Fin (n+1))) (i : Fin n) :
    i ∈ lower S ↔ i.succ ∈ S := by simp [lower]

lemma retained_zero (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) {S : Finset (Fin (n+1))}
    (hS : 0 ∈ S) (P : Vec Space (n+1)) :
    retained v L m S P = retained v L m (lower S) (drop P) := by
  simp only [retained,Fin.sum_univ_succ,hS,true_or,or_true,ite_true,sum_const_zero,zero_add,
    lower_mem,link,Fin.succ_inj,drop,Function.comp_apply]

end Bulk.Reef
