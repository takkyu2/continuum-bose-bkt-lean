module

public import Bulk.OrderTest

/-! # The independent uniform sequence as a first coordinate and an independent tail -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}
open MeasureTheory
open scoped unitInterval


abbrev Stream := ℕ → I

def joint : Measure Stream := Measure.infinitePi fun _ : ℕ => (volume : Measure I)

instance joint_probability : IsProbabilityMeasure joint := by unfold joint; infer_instance

def cons (p : I × Stream) : Stream
  | 0 => p.1
  | j+1 => p.2 j

lemma measurable_cons : Measurable cons := by
  refine measurable_pi_iff.mpr ?_
  rintro (_|j)
  · exact measurable_fst
  exact (measurable_pi_apply j).comp measurable_snd

lemma cons_event (S : Finset ℕ) (T : ℕ → Set I) :
    cons ⁻¹' Set.pi S T =
      (if 0 ∈ S then T 0 else Set.univ) ×ˢ
      Set.pi ((S.erase 0).image Nat.pred) (fun j => T (j+1)) := by
  ext p
  rw [Set.mem_preimage,Set.mem_prod]
  simp only [Set.mem_pi,mem_coe,mem_image,mem_erase]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · split
      · exact h 0 ‹_›
      trivial
    rintro j ⟨(_|k),⟨h0,hk⟩,rfl⟩
    · exact False.elim (h0 rfl)
    exact h (k+1) hk
  rintro ⟨h₁,h₂⟩ (_|j) hj
  · rw [ite_eq_left hj] at h₁
    exact h₁
  exact h₂ j ⟨j+1,⟨Nat.succ_ne_zero _,hj⟩,rfl⟩

lemma cons_map : ((volume : Measure I).prod joint).map cons = joint := by
  refine Measure.eq_infinitePi (μ:=fun _ : ℕ => (volume : Measure I)) fun S T hT => ?_
  rw [Measure.map_apply measurable_cons (MeasurableSet.pi S.countable_toSet fun i _ => hT i),
    cons_event,Measure.prod_prod,joint,Measure.infinitePi_pi _ (fun i _ => hT _),prod_image]
  · have he : (∏ i ∈ S.erase 0, volume (T (i.pred+1))) =
        ∏ i ∈ S.erase 0, volume (T i) := by
      refine prod_congr rfl fun i hi => ?_
      have hn := (mem_erase.mp hi).1
      rw [Nat.pred_eq_sub_one, Nat.sub_add_cancel (by omega : 1 ≤ i)]
    rw [he]
    split
    · exact mul_prod_erase S (fun i => volume (T i)) ‹_›
    next hn => rw [measure_univ,one_mul,erase_eq_of_notMem hn]
  intro i hi j hj h
  have h₁ := (mem_erase.mp hi).1
  have h₂ := (mem_erase.mp hj).1
  rw [Nat.pred_eq_sub_one,Nat.pred_eq_sub_one] at h
  omega

end Bulk.PD
