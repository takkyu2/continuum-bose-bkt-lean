module

public import Bulk.BeaconRetain
public import Bulk.BeaconRobust

/-! # Loss of a protected leg in the pair of expansions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn.Beacon
open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J b m k N : ℕ} {X : Par} {p q ε η D H r : ℝ}
    {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j}


variable [NeZero X.N] {θ : Frozen n j G} {ξ : G → (Fin j → Space) × (Fin j → Space)}

def paid (X : Par) (q : ℝ) (B : Place n) (σ : Finset (Fin n)) (P Q : Arms n j) :=
  retain q * (robust X σ P Q B).card

def paidSum (X : Par) (G : Finset (Fin n)) (U : Weights n j) (A B y : Place n)
    (ω : Inner (Fin n) j) :=
  weightSum G (fun S => U S (fstArm A ω) A y) (fun S => U S (sndArm y ω) y B)
    (fun S T => admitted X G (S ∪ T) A B y ω)

lemma paid_le (h : Scales X H j) (hν : 0 ≤ X.ν) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) (hg : surv X σ A B y (join G θ ξ) = G)
    (hf : sumFst G U A y (outer G θ) * sumSnd G U B y (outer G θ) ≠ ∞) :
    paid X q B σ (fstArm A (join G θ ξ)) (sndArm y (join G θ ξ)) *
        (sumFst G U A y (outer G θ) * sumSnd G U B y (outer G θ)) ≤ paidSum X G U A B y (outer G θ) := by
  have hc : Cond X σ G A B y (outer G θ) := cond_join.mp ((surv_eq_iff h.step.le _).mp hg).1
  refine keep_both hq hq' ?_ ?_ ?_ hf
  · intro i hi
    simpa only [Finset.card_singleton,pow_one,sumFst] using
      (expansion_fst hU hc).2 {i} (Finset.singleton_subset_iff.mpr (robust_subset h hg hi))
        (G.powerset.filter fun S => i ∈ S) (fun S => by
          rw [Finset.mem_filter,Finset.mem_powerset,Finset.singleton_subset_iff])
  · intro i hi
    simpa only [Finset.card_singleton,pow_one,sumSnd] using
      (expansion_snd hU hc).2 {i} (Finset.singleton_subset_iff.mpr (robust_subset h hg hi))
        (G.powerset.filter fun S => i ∈ S) (fun S => by
          rw [Finset.mem_filter,Finset.mem_powerset,Finset.singleton_subset_iff])
  · intro i hi S hs T ht ha hb
    exact robust_admit h hν hg (Finset.union_subset (Finset.mem_powerset.mp hs)
      (Finset.mem_powerset.mp ht)) hi (by simp [ha,hb])

lemma average_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {I f : Ω → ℝ≥0∞}
    {k x z : ℝ≥0∞} (hk : k ≠ 0) (hm : Measurable I)
    (hI : ∫⁻ a, I a ∂μ = k * z) (hI' : ∫⁻ a, I a ∂μ ≠ ∞)
    (h : ∀ a, I a ≠ 0 → z ≠ ∞ → f a * z ≤ x) : ∫⁻ a, I a * f a ∂μ ≤ k * x := by
  rcases eq_or_ne z 0 with hz | hz
  · refine le_trans (lintegral_mono (g:=fun a => I a * ⊤) fun a => mul_le_mul_right le_top _) ?_
    rw [lintegral_mul_const _ hm,hI,hz,mul_zero,zero_mul]
    exact zero_le
  have hz' : z ≠ ∞ := by
    intro he
    exact hI' (by rw [hI,he,ENNReal.mul_top hk])
  refine (ENNReal.mul_le_mul_iff_right hz hz').mp ?_
  calc
    _ = ∫⁻ a, z * (I a * f a) ∂μ := (lintegral_const_mul' _ _ hz').symm
    _ ≤ ∫⁻ a, I a * x ∂μ := lintegral_mono fun a => by
      by_cases ha : I a = 0
      · simp [ha]
      rw [mul_comm z,mul_assoc]
      exact mul_le_mul_right (h a ha hz') _
    _ = _ := by rw [lintegral_mul_const _ hm,hI];ring

end Bulk.Turn.Beacon
