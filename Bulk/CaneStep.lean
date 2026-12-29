module

public import Bulk.CaneVisit
public import Bulk.CanePair

/-! # When a close neighbour is removed the next point witnesses the contact -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cane
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology Lagoon Current Pond Inlet
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {i : Fin n} {O : Fin m → Space} {U V B K H : ℝ≥0∞}

lemma step (O : Fin m → Space) (L R : ℝ) (b : ℝ) (K : ℝ≥0∞) (q : Space)
    (P : Vec Space n) (p : Space) :
    witness L R b K O q (n+1) (put p P) ≤ witness L R b K O q n P + contact L R b O q p := by
  unfold witness contact
  conv_rhs => rw [roots,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  refine (mul_le_mul_right (flag_step L R b K (O j) q P p) _).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left' (by unfold disk; split <;> simp))

lemma visit (h : Separated L R O) (hR : 0 < R) (b : ℝ) (K : ℝ≥0∞) (q : Space) :
    Visit (witness L R b K O q) (contact L R b O q) := by
  refine ⟨fun j => ?_,fun j P σ => ?_,fun P => witness_le h hR b K q P,
    fun P p => step O L R b K q P p⟩
  · unfold witness
    refine Finset.measurable_sum _ fun i _ => Measurable.const_mul ?_ _
    unfold flag count meetings
    apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) _ measurable_const
    fun_prop
  simp only [witness,flag_perm]

end Bulk.Cane
