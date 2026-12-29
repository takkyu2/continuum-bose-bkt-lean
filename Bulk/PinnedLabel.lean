module

public import Bulk.PinnedLimit
public import Bulk.TwistReverse
public import Bulk.PeierlsSum
public import Bulk.TurnTag

/-! # Exchangeability survives conditioning on any total winding event -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pinned

open MeasureTheory Set Classical Block Route Survive Turn
open scoped ENNReal Nat
open Bulk.Cubic (Vertex)
open Cut Limit

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}

open Bulk.Kernel Bulk.Vector
open BoseGas2D.Gas (orbit)
open BoseGas2D.Gas.Tag (relabel)

variable {L t : ℝ} {v : Space → ℝ≥0∞}

lemma perm_integral (L : ℝ) (σ : Perm (Fin n)) (F : Place n → ℝ) :
    (∫ X, F (X ∘ σ) ∂cellVol L n) = ∫ X, F X ∂cellVol L n := by
  unfold cellVol
  rw [← integral_indicator (Limit.measurableSet_cells L n),
    ← integral_indicator (Limit.measurableSet_cells L n),
    ← Peierls.integral_comp_perm σ ({X : Place n | ∀ i, X i ∈ cell L}.indicator F)]
  refine integral_congr_ae (.of_forall fun X => ?_)
  have he : (∀ i, X i ∈ cell L) ↔ ∀ i, (X ∘ σ) i ∈ cell L :=
    ⟨fun h i => h _,fun h i => by simpa using h (σ.symm i)⟩
  simp only [Set.indicator_apply,Set.mem_ofPred_eq,he]

lemma shift_perm (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (e π : Perm (Fin n)) (u : Images n) :
    wTrace v L t (e.permCongr π) (u ∘ e.symm) = wTrace v L t π u := by
  unfold wTrace shiftTrace
  rw [← perm_integral L e.symm (fun X : Place n => planeKernel v L t X
    (fun i => (X ∘ (e.permCongr π)) i + period L ((u ∘ e.symm) i)))]
  refine integral_congr_ae (.of_forall fun X => ?_)
  let g : Move n := ⟨e.symm,0⟩
  have h := (lifted_invariant hv hL ht).inv g X (move L ⟨π,u⟩ X)
  rw [lifted,lifted] at h
  have hk := isDominated_planeKernel (ι := Fin n) hv.measurable L ht
  have hh := (ENNReal.ofReal_eq_ofReal_iff (hk.nonneg _ _) (hk.nonneg _ _)).mp h
  have h1 : move L g X = X ∘ e.symm := by ext; simp [Cut.move,g,Unfold.period_zero]
  have h2 : move L g (move L (⟨π,u⟩ : Move n) X) = fun i =>
      ((X ∘ e.symm) ∘ (e.permCongr π)) i + period L ((u ∘ e.symm) i) := by
    funext i
    simp [Cut.move,g,Unfold.period_zero,Equiv.permCongr_apply]
  rw [h1,h2] at hh
  exact hh

lemma weight_perm (E : Event) (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (e π : Perm (Fin n)) :
    weight E L (planeKernel v L t) (e.permCongr π) = weight E L (planeKernel v L t) π := by
  let σ : Perm (Images n) :=
    ⟨(· ∘ e.symm),(· ∘ e),by intro u;ext i;simp,by intro u;ext i;simp⟩
  change (∑' u, ticket E u * wTrace v L t (e.permCongr π) u) =
    ∑' u, ticket E u * wTrace v L t π u
  rw [← σ.tsum_eq (fun u => ticket E u * wTrace v L t (e.permCongr π) u)]
  refine tsum_congr fun u => ?_
  have he : ticket E (σ u) = ticket E u := by
    unfold ticket
    rw [show (∑ i, (σ u) i) = ∑ i, u i from Equiv.sum_comp e.symm u]
  rw [he,show σ u = u ∘ e.symm from rfl,shift_perm hv hL ht]

end Bulk.Pinned
