module

public import Bulk.RejectionMass

/-! # A joint estimate with the original interaction in the denominator -/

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


variable [Fintype ι] [DecidableEq ι] {X₁ Y₁ : ι → Space}

def dirty (L h r ε : ℝ) (V₁ V₂ : Finset Space) (X₁ Y₁ : ι → Space)
    (T₁ : ι → Paths n j) :=
  ∀ i, ¬ Kiln.Safe L h r ε V₁ V₂ (X₁ i) (Y₁ i) (T₁ i)

omit [DecidableEq ι] in
lemma dirty_meas (L h r ε : ℝ) (V₁ V₂ : Finset Space) (X₁ Y₁ : ι → Space) (n j : ℕ) :
    MeasurableSet {P : ι → Paths n j | dirty L h r ε V₁ V₂ X₁ Y₁ P} :=
  Survive.measurableSet_forall_fin fun i =>
    ((Kiln.safe_meas L h r ε V₁ V₂ (X₁ i) (Y₁ i) n j).preimage (measurable_pi_apply i)).compl

lemma integral (F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q)
    (e : Kiln.Rows L h r s H b D (k+1) E V₁ V₂ X₁ Y₁) (l : ℕ) :
    (∫⁻ N, if dirty L h r ε V₁ V₂ X₁ Y₁ (group ha X₁ N)
      then Depot.weight ha v L h r l E X₁ Y₁ N else 0 ∂Measure.pi fun _ => volumeRow L a) ≤
      ENNReal.ofReal (2*ξ)^Fintype.card ι *
      ∫⁻ N, Depot.weight ha v L h r l E X₁ Y₁ N ∂Measure.pi fun _ => volumeRow L a := by
  let f (i : ι) := Kiln.weighted (n:=k+1) v L h l E (Kiln.dirt L h r ε V₁ V₂ (X₁ i) (Y₁ i))
  have hf (i) : Measurable (f i) := (Kiln.dirt_meas ..).mul (density_meas F.meas ..)
  let μ := fun i => room ha L h r (X₁ i) (Y₁ i)
  let : ∀ i, IsFiniteMeasure (μ i) := fun _ => F.finite _ _
  refine le_trans ?_ ((compare F e l).trans (mul_le_mul_right ?_ _))
  · change _ ≤ ∏ i, ∫⁻ P, f i P ∂μ i
    rw [← ArmExpansion.lintegral_prod_apply μ hf]
    have hm : Measurable (fun P : ι → Paths (k+1) j => ∏ i, f i (P i)) :=
      Finset.measurable_fun_prod univ fun i _ => (hf i).comp (measurable_pi_apply i)
    unfold μ
    rw [Depot.all F.toFit X₁ Y₁ hm]
    refine lintegral_mono fun N => ?_
    split
    · rename_i hs
      unfold Depot.weight
      apply mul_le_mul_right
      simp only [Depot.joint,f,Kiln.weighted,Kiln.dirt,ite_eq_right (hs _),one_mul]
      apply mul_le_of_le_one_right'
      rw [← Basin.fac_zero,Basin.fac_le]
      exact neg_nonpos.mpr (BoseGas2D.Gas.pairSum_nonneg (system F.meas L F.step l (k+1) j).nn _)
    exact bot_le
  rw [Smith.density F.toFit]
  exact lintegral_mono fun N => by split <;> first | exact le_rfl | exact bot_le

end Bulk.Rejection
