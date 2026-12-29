module

public import Bulk.BayUniform
public import Bulk.VisitBoundBoxes

/-! # Counting isolated labels near an arbitrary centre -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

def charge (D : ℝ) (o p : Space) := ENNReal.ofReal (‖p-o‖/D)
lemma charge_meas (D : ℝ) (o : Space) : Measurable (charge D o) := by unfold charge; fun_prop

def capacity (L D : ℝ) (k : ℕ) := (2*⌈D/(L/k)⌉₊+1)^3

open Classical in
lemma flag_local (hL : 0 < L) (hD : 0 < D) [NeZero k] (o : Space) (S : Finset (Fin n))
    (P : Vec Space n) (hs : 2*capacity L D k ≤ S.card) :
    (S.card:ℝ≥0∞)*ENNReal.ofReal (1/2) ≤ ∑ i ∈ S, (flag L k i P + charge D o (P i)) := by
  let B := fun i => ¬Busy L k i P ∧ ‖P i-o‖ ≤ D
  let W := S.filter B
  have hi : Set.InjOn (fun i => boxOf L k (P i)) ↑W := by
    intro i h l _ he
    exact by_contra fun hn => (mem_filter.mp h).2.1 ⟨l,Ne.symm hn,he⟩
  have hs' : W.image (fun i => boxOf L k (P i)) ⊆ boxNear ⌈D/(L/k)⌉₊ {boxOf L k o} := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact VisitBound.boxOf_mem_ceil hL (mem_filter.mp hi).2.2
  have he := (card_le_card hs').trans (FieldBound.card_boxNear_le _ _)
  rw [card_image_of_injOn hi,card_singleton,one_mul] at he
  have hu : S.card ≤ 2*(S.filter fun i => ¬ B i).card := by
    have hc := card_filter_add_card_filter_not (s:=S) (p:=B)
    change W.card ≤ capacity L D k at he
    unfold W at he
    omega
  have hh : 2*ENNReal.ofReal (1/2) = 1 := by
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)];norm_num
  refine le_trans (mul_le_mul_left (show (S.card:ℝ≥0∞) ≤
    2*(S.filter fun i => ¬B i).card by exact_mod_cast hu) _) ?_
  rw [mul_right_comm,hh,one_mul]
  conv_lhs => rw [← mul_one ((S.filter fun i => ¬B i).card:ℝ≥0∞),← nsmul_eq_mul]
  refine le_trans ?_ (sum_le_sum_of_subset (f:=fun i => flag L k i P + charge D o (P i))
    (filter_subset (fun i => ¬B i) S))
  rw [← sum_const]
  refine sum_le_sum fun i hi => ?_
  by_cases hb : Busy L k i P
  · simp [flag,hb]
  have ht : D < ‖P i-o‖ := lt_of_not_ge fun h => (mem_filter.mp hi).2 ⟨hb,h⟩
  exact le_add_left (ENNReal.one_le_ofReal.mpr ((one_le_div hD).mpr ht.le))

end Bulk.Shoal
