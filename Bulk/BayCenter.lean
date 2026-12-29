module

public import Bulk.BayAccess

/-! # A uniform window of interior slices -/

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

def Interior (h : ℝ) (I : Finset (Fin j)) : Prop :=
  ∀ i ∈ I, duration h j / 4 ≤ start h i ∧ duration h j / 4 ≤ finish h i

lemma window (hh : 0 < h) (m : ℕ) : ∃ I : Finset (Fin (4*m+3)), Interior h I ∧ I.card = m+1 := by
  let e : Fin (m+1) ↪ Fin (4*m+3) :=
    ⟨fun i => ⟨m+i.val, by omega⟩,fun i k h => by
      have := congrArg Fin.val h
      simp at this
      exact Fin.ext this⟩
  refine ⟨univ.map e,?_,by simp⟩
  intro i hi
  obtain ⟨l,_,rfl⟩ := mem_map.mp hi
  have hl : (l.val:ℝ) ≤ m := by exact_mod_cast (show l.val ≤ m by omega)
  have hel : (e l).val = m+l.val := rfl
  simp only [duration,start,finish,hel]
  push_cast
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hl hh.le,
    show 0 ≤ (m:ℝ)*h by positivity,show 0 ≤ (l:ℝ)*h by positivity]

lemma Interior.width (hi : Interior h I) (hh : 0 < h) {i : Fin j} (hI : i ∈ I) :
    duration h j / 8 ≤ spread (start h i) (finish h i) ∧
    spread (start h i) (finish h i) ≤ duration h j := by
  have ha := start_pos hh i
  have hb := finish_pos hh i
  have hd := time_add h i
  constructor
  · have hu := le_min (hi i hI).1 (hi i hI).2
    linarith [spread_lower ha hb]
  · rw [spread,← hd,div_le_iff₀ (by positivity)]
    nlinarith

def gate (I : Finset (Fin j)) (G : Tests j) (w : Fin (j+1) → Space) :=
  ∑ i ∈ I, G i (w i.succ)

lemma gate_meas (I : Finset (Fin j)) (hG : ∀ i, Measurable (G i)) :
    Measurable (gate I G) :=
  Finset.measurable_sum _ fun i _ => (hG i).comp (measurable_pi_apply _)

lemma gate_eq (I : Finset (Fin j)) (hG : ∀ i, Measurable (G i)) (h : ℝ) (p q : Space) :
    armIntegral h p q (gate I G) = ∑ i ∈ I, slice h p q i (G i) :=
  arm_sum h p q I (f:=fun i (w : Fin (j+1) → Space) => G i (w i.succ))
    (fun i => (hG i).comp (measurable_pi_apply _))

end Bulk.Bay
