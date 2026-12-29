module

public import Bulk.BayGain
public import Bulk.FieldBoundBoxes
public import Bulk.SurviveFlag

/-! # Counting particles with at least one other occupant of their box -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}
variable {R : ℝ} {I : Finset (Fin j)} {G H : Tests j} {U : Fin j → Space → ℝ}
open Classical

def Busy (L : ℝ) (k : ℕ) (i : Fin n) (P : Fin n → Space) : Prop :=
  ∃ l : Fin n, l ≠ i ∧ boxOf L k (P i) = boxOf L k (P l)

def flag (L : ℝ) (k : ℕ) (i : Fin n) (P : Fin n → Space) : ℝ≥0∞ :=
  if Busy L k i P then 1 else 0

lemma flag_meas (L : ℝ) (k : ℕ) (i : Fin n) : Measurable (flag L k i) := by
  have hm : MeasurableSet {P | Busy L k i P} := by
    simp only [Busy,Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro l
    by_cases he : l = i
    · simp [he]
    simp only [ne_eq,he,not_false_eq_true,true_and]
    have ht : Measurable fun P : Vec Space n => (P i, P l) := by fun_prop
    exact (FieldBound.measurableSet_boxOf_eq L k).preimage ht
  exact Measurable.ite hm measurable_const measurable_const

lemma flag_le (L : ℝ) (k : ℕ) (i : Fin n) (P : Fin n → Space) : flag L k i P ≤ 1 := by
  unfold flag; split <;> simp

lemma flag_sum (L : ℝ) (k : ℕ) [NeZero k] (S : Finset (Fin n)) (P : Fin n → Space)
    (hS : 2*k^3 ≤ S.card) :
    (S.card:ℝ≥0∞) ≤ 2 * ∑ i ∈ S, flag L k i P := by
  let A := S.filter fun i => ¬Busy L k i P
  have ha : Set.InjOn (fun i => boxOf L k (P i)) ↑A := by
    intro i hi l _ he
    exact by_contra fun hn => (mem_filter.mp hi).2 ⟨l,Ne.symm hn,he⟩
  have hb : A.card ≤ k^3 := by
    have h := card_le_univ (A.image (fun i => boxOf L k (P i)))
    rw [card_image_of_injOn ha] at h
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using h
  have hm : S.card ≤ 2 * (S.filter fun i => Busy L k i P).card := by
    have he := card_filter_add_card_filter_not (s:=S) (p:=fun i => Busy L k i P)
    unfold A at hb; omega
  simp only [flag,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hm

lemma flag_perm (L : ℝ) (k : ℕ) (σ : Perm (Fin n)) (P : Fin n → Space) (i : Fin n) :
    flag L k i (P ∘ σ) = flag L k (σ i) P := by
  have he : Busy L k i (P ∘ σ) ↔ Busy L k (σ i) P := by
    constructor
    · rintro ⟨l,h1,h2⟩; exact ⟨σ l,σ.injective.ne h1,h2⟩
    · rintro ⟨l,h1,h2⟩
      refine ⟨σ.symm l,fun e => h1 (by rw [← e];simp),?_⟩
      simpa using h2
  simp only [flag,he]

end Bulk.Bay
