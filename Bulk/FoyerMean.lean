module

public import Bulk.FoyerGrid
public import Bulk.BeaconMarks

/-! # The exact marking factor in the sum of cut kernels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Foyer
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
variable [NeZero g] {p₀ : ℝ}
open Atrium
variable {κ₀ : ℝ}


open Turn.Beacon (chosen chosen_nn)

lemma selected (ha : 0 ≤ α) (ha' : α ≤ 1) (f : Fin n → ℝ≥0∞) :
    (∑ W : Finset (Fin n), ENNReal.ofReal (markWeight α W) * ∑ i ∈ W, f i) =
      ENNReal.ofReal α * ∑ i, f i := by
  have hh := Sail.law (ι:=Fin n) ha ha'
  have he (W : Finset (Fin n)) : (∑ i ∈ W, f i) = ∑ i, ENNReal.ofReal (chosen i W) * f i := by
    simp [chosen,apply_ite ENNReal.ofReal,ite_mul,← sum_filter]
  simp_rw [he]
  simp only [show ∀ i, chosen i (univ : Finset (Fin n)) = 1 from fun i => by simp [chosen],
    ENNReal.ofReal_one,one_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [← mul_assoc,← sum_mul,← ENNReal.ofReal_mul (hh.nn _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun W _ => mul_nonneg (hh.nn W) (chosen_nn ..))]
  exact congrArg (fun z => ENNReal.ofReal z * f i) (Turn.Beacon.first hh i)

def opened (v : Space → ℝ≥0∞) (L h : ℝ) (l n j : ℕ) :=
  (n ! : ℝ≥0∞)⁻¹ * sumAll L (fun π (P : Paths n j) => ∑ i, Portal.broken v L h l π P i)

lemma open_mean (hv : Measurable v) (ha : 0 ≤ α) (ha' : α ≤ 1) (L h : ℝ) (l n j k : ℕ) :
    (∑ W, ENNReal.ofReal (markWeight α W) * openGrid v L h l n j k W) =
      ENNReal.ofReal α * opened v L h l n j := by
  simp only [openGrid,opened,mul_left_comm _ ((n ! : ℝ≥0∞)⁻¹),← mul_sum]
  refine congrArg (fun x : ℝ≥0∞ => (n ! : ℝ≥0∞)⁻¹*x) ?_
  unfold sumAll
  rw [mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun π _ => ?_
  have hm (W : Finset (Fin n)) : Measurable (fun P : Paths n j =>
      ∑ i ∈ W, Portal.broken v L h l π P (path π i k)) :=
    Finset.measurable_sum _ fun _ _ => Portal.broken_meas hv L h l π _
  have hu (W : Finset (Fin n)) := (hm W).const_mul (ENNReal.ofReal (markWeight α W))
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← lintegral_finsetSum _ (fun W _ => hu W)]
  refine lintegral_congr fun P => ?_
  rw [selected ha ha' (fun i => Portal.broken v L h l π P (path π i k))]
  exact congrArg (_ * ·) (Equiv.sum_comp (π^k : Perm (Fin n)) (Portal.broken v L h l π P))

end Bulk.Foyer
