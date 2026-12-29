module

public import Bulk.BayCenter

/-! # A measurable test in each fixed environment suffices for the bridge comparison -/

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

def tax (v : Space → ℝ≥0∞) (R t : ℝ) := yieldRate v R t * ENNReal.ofReal (1/8)

theorem select (hv : IsRepulsive v) (hr : ∀ x, R < ‖x‖ → v x = 0)
    (hh : 0 < h) (ht : 1 ≤ duration h j) (hi : Interior h I)
    (hH : ∀ i, Access v (duration h j) (U i) (H i)) (p q : Space) :
    ∃ G : Tests j, (∀ i, Probe v (G i)) ∧ (∀ i z, (G i z).toReal ≤ U i z) ∧
      yieldRate v R (duration h j) * armIntegral h p q (gate I H) ≤
        armIntegral h p q (bill G) + I.card * (tax v R (duration h j) * walk (duration h j) p q) := by
  have sel (i : Fin j) :
      ∃ F, Probe v F ∧ (∀ z, (F z).toReal ≤ U i z) ∧ (i ∈ I →
        yieldRate v R (duration h j) * slice h p q i (H i) ≤
          slice h p q i F + tax v R (duration h j) * walk (duration h j) p q) := by
    by_cases hm : i ∈ I
    · obtain ⟨ha,hb⟩ := hi.width hh hm
      obtain ⟨F,hF,hU,he⟩ := comparison hv hr ht
        (spread_pos (start_pos hh i) (finish_pos hh i)) hb ha (hH i)
        (center (start h i) (finish h i) p q)
      refine ⟨F,hF,hU,fun _ => ?_⟩
      rw [slice_eq hh p q i (hH i).meas,slice_eq hh p q i hF.meas,mul_left_comm,
        mul_comm (tax _ _ _),← mul_add]
      exact mul_le_mul_right he _
    exact ⟨fun _ => 0,⟨measurable_const,0,fun _ => bot_le⟩,
      fun y => by simpa using (hH i).pos y,fun h => (hm h).elim⟩
  choose G hG hU he using sel
  refine ⟨G,hG,hU,?_⟩
  rw [gate_eq I (fun i => (hH i).meas),bill_eq (fun i => (hG i).meas),mul_sum]
  refine le_trans (sum_le_sum fun i hi => he i hi) ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add (sum_le_sum_of_subset (f:=fun i => slice h p q i (G i)) (subset_univ I)) le_rfl

end Bulk.Bay
