module

public import Bulk.RejectionPool
public import Bulk.RejectionBound

/-! # Counting all ways to select one rejected row at each site -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rejection
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
open Estuary Yard Basin
open Cove (Vec)
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim)
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_pi_pi)
variable {X Y : Fin n → Space} {Z : Paths (spare σ k G).card j}
    {T₀ : G → Paths (k+1) j} {e : Aligned k W G σ π}
open Depot
variable {A₁ : G → Space} {O : Point → Space}
open Dial Side Bulk.Cubic
variable {P₀ : ℝ} {o : Space} {obs : Bulk.Test p}
open Hearth Gauge
variable {V₁ V₂ : Finset Space} {ξ : ℝ}


variable {T₁ : Paths n j → Point → Finset (Fin n)}

def draws (L h r s H b D : ℝ) (k : ℕ) (W I : Finset (Fin n))
    (π : Perm (Fin n)) (S : Finset Point) (X : Paths n j → Point → Finset (Fin n))
    (w : S → Fin n) (P : Paths n j) :=
  Peak L h r s H b D k W π P I ∧ ∀ z : S, w z ∈ X P z

lemma draws_meas (L h r s H b D : ℝ) (k : ℕ) (W I : Finset (Fin n))
    (π : Perm (Fin n)) (S : Finset Point) (w : S → Fin n)
    (hm : ∀ z i, MeasurableSet {P | i ∈ T₁ P z}) :
    MeasurableSet {P | draws L h r s H b D k W I π S T₁ w P} :=
  (peak_meas ..).inter (Survive.measurableSet_forall_fin fun (z : S) => hm z (w z))

lemma count (J₀ : Finset (Fin n)) :
    (∑ i : Fin n, if i ∈ J₀ then (1:ℝ≥0∞) else 0) = (J₀.card:ℝ≥0∞) := by
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]

lemma ways (S : Finset Point) (X : Point → Finset (Fin n)) (V : ℝ≥0∞) :
    (∏ z ∈ S, ((X z).card:ℝ≥0∞)) * V =
      ∑ w : S → Fin n, if ∀ z : S, w z ∈ X z then V else 0 := by
  rw [← prod_attach,show S.attach = (univ : Finset S) by ext;simp]
  simp_rw [← count]
  rw [Fintype.prod_sum (fun z : S => fun i : Fin n => if i ∈ X z then (1:ℝ≥0∞) else 0),sum_mul]
  refine sum_congr rfl fun w _ => ?_
  by_cases he : ∀ z : S, w z ∈ X z
  · rw [ite_eq_left he,prod_eq_one (fun i _ => ite_eq_left (he i)),one_mul]
  rw [ite_eq_right he]
  obtain ⟨z,hz⟩ := not_forall.mp he
  rw [prod_eq_zero (mem_univ z) (ite_eq_right hz),zero_mul]

end Bulk.Rejection
