module

public import Bulk.BeaconBack
public import Bulk.BeaconObserve

/-! # Returning to the actual arms while retaining almost all protected rows -/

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


variable [NeZero X.N] {θ : Frozen n j G}

lemma paid_eq (h : Scales X H j) (π : Perm (Fin n)) :
    ∑ S ∈ G.powerset, ∑ T ∈ G.powerset, observe X U A B σ G S T π .count θ y =
      common X σ G A B y (outer G θ) * paidSum X G U A B y (outer G θ) := by
  unfold paidSum weightSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  simp only [observe,measureAt,reading,density_piece h (Finset.mem_powerset.mp hS)
    (Finset.mem_powerset.mp hT),mul_assoc]

lemma paid_inner (h : Good X H j) (hv : Measurable X.v) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) (π : Perm (Fin n)) :
    ∫⁻ ξ, (if surv X σ A B y (join G θ ξ) = G then full X A B y (join G θ ξ) else 0) *
      (ENNReal.ofReal (markWeight X.α σ) *
        paid X q B σ (fstArm A (join G θ ξ)) (sndArm y (join G θ ξ))) ≤
      ∑ S ∈ G.powerset, ∑ T ∈ G.powerset, observe X U A B σ G S T π .count θ y := by
  rw [paid_eq h.toScales,common_eq]
  simp_rw [full_join h.step.le]
  by_cases he : envWeight X σ G A B y (outer G θ) = 0
  · simp [he]
  have hc : Cond X σ G A B y (outer G θ) := of_not_not (fun hn => he (envWeight_of_not hn))
  let I := fun ξ : G → (Fin j → Space) × (Fin j → Space) =>
    inFst X G A y (outer G θ) (fun i => (ξ i).1) * inSnd X G B y (outer G θ) (fun i => (ξ i).2)
  let f := fun ξ => paid X q B σ (fstArm A (join G θ ξ)) (sndArm y (join G θ ξ))
  have hm : Measurable I :=
    ((measurable_inFst hv _).comp (by fun_prop)).mul ((measurable_inSnd hv _).comp (by fun_prop))
  have hf : Measurable f := (robust_meas hv σ
    (measurable_fstArm (A:=fun _ => A) measurable_const (measurable_join G θ))
    (measurable_sndArm (y:=fun _ => y) measurable_const (measurable_join G θ))
    (B:=fun _ => B) measurable_const).const_mul _
  have h1 : ∫⁻ ξ, I ξ * f ξ ≤ (∏ i ∈ G, armPair X G A B y (outer G θ) i (y i)) *
      paidSum X G U A B y (outer G θ) := by
    refine average_le (Finset.prod_ne_zero_iff.mpr fun i hi => armPair_ne_zero h.toScales
      (hc.2.1 i hi)) hm (lintegral_in hv hU hc) (lintegral_in_ne_top hv h.step) ?_
    intro ξ hi ht
    have hg : surv X σ A B y (join G θ ξ) = G := by
      by_contra hn
      have hr := full_join (X:=X) (σ:=σ) (A:=A) (b:=B) (y:=y) (θ:=θ) (ξ:=ξ) h.step.le
      rw [ite_eq_right hn] at hr
      exact mul_ne_zero he hi hr.symm
    exact paid_le h.toScales (by rw [h.area];norm_num) hq hq' hU hg ht
  let c := ENNReal.ofReal (markWeight X.α σ) * envWeight X σ G A B y (outer G θ)
  rw [mul_assoc (ENNReal.ofReal (markWeight X.α σ) * envWeight X σ G A B y (outer G θ))]
  refine le_trans ?_ (mul_le_mul_right h1 c)
  have hmf : Measurable fun ξ => I ξ * f ξ := hm.mul hf
  rw [← lintegral_const_mul _ hmf]
  refine le_of_eq (lintegral_congr fun ξ => ?_)
  unfold c I f
  ring

end Bulk.Turn.Beacon
