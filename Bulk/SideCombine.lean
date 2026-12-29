module

public import Bulk.SideFields
public import Bulk.SideSlice

/-! # Integrating the inequality on one fiber -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Side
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


lemma combine (ha : a+1 = (k+1)*(j+1)) (L : ℝ) (W G : Finset (Fin n)) (σ : Perm (Fin n))
    {F : Perm (Fin n) → Paths n j → ℝ≥0∞} (hf : ∀ π, Measurable (F π)) :
    (∑ π, if Aligned k W G σ π then ∫⁻ P, F π P ∂Law L n j else 0) =
      ∫⁻ z, ∑ π, atField ha L W G σ F π z ∂measure σ k G L j := by
  rw [lintegral_finsetSum _ fun π _ => field_meas ha L W G σ (hf π)]
  refine sum_congr rfl fun π _ => ?_
  rw [measure,lintegral_prod _ (field_meas ha L W G σ (hf π)).aemeasurable]
  exact chart_sum ha L W G σ hf π

lemma money (ha : a+1 = (k+1)*(j+1)) (L : ℝ) (W G : Finset (Fin n)) (σ : Perm (Fin n))
    {F R : Perm (Fin n) → Paths n j → ℝ≥0∞} (hf : ∀ π, Measurable (F π))
    (hr : ∀ π, Measurable (R π))
    (hs : ∀ z, (∑ π, atField ha L W G σ F π z) * K ≤ ∑ π, atField ha L W G σ R π z) :
    (∑ π, if Aligned k W G σ π then ∫⁻ P, F π P ∂Law L n j else 0) * K ≤
      ∑ π, if Aligned k W G σ π then ∫⁻ P, R π P ∂Law L n j else 0 := by
  rw [combine ha L W G σ hf,combine ha L W G σ hr,
    ← lintegral_mul_const _ (Finset.measurable_fun_sum univ fun π _ => field_meas ha L W G σ (hf π))]
  exact lintegral_mono hs

end Bulk.Side
