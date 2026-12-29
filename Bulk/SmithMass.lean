module

public import Bulk.SmithParcel

/-! # Exact screened mass at fixed exterior -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Smith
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


lemma row (F : Fit ha v C R L h r s A H) (e : Aligned k W G σ π) (l : ℕ)
    (hr : Witness L h r s H b D ε k W I G σ Z A₁ τ Q) :
    let Y := Depot.head σ k G Z A₁
    (∫⁻ M, sliceMass v L h r s H b D ε l k W I G π (fill ha e Z A₁ M)
      ∂Measure.pi fun _ => volumeRow L a) =
      outer v L h l σ k G Z A₁ * Anvil.mass ha v L h r s H ε l Z
        (origins I Q) (terminals k I τ Q) G Y (endAt σ k Y) σ π := by
  intro Y
  by_cases he : Legal L h r s H k Z G Y (endAt σ k Y) σ π
  · let X := last G (endAt σ k Y) π
    let J := screen (n:=k+1) (j:=j) L h r ε (origins I Q) (terminals k I τ Q) A₁ X
    have hm : Measurable (fun M =>
        if J (group ha A₁ M) then Depot.weight ha v L h r l Z A₁ X M else 0) :=
      Measurable.ite ((screen_meas L h r ε (origins I Q) (terminals k I τ Q) A₁ X (k+1) j).preimage (group_meas ha A₁)) (weight_meas F ..) measurable_const
    rw [Anvil.mass,ite_eq_left he,head_first,density F,← lintegral_const_mul _ hm]
    refine lintegral_congr fun M => ?_
    simp only [sliceMass,criterion ha e F.step hr M]
    change (if Legal L h r s H k Z G Y (endAt σ k Y) σ π ∧
        (∀ i, Inside L r (A₁ i) (group ha A₁ M i)) ∧ J (group ha A₁ M) then _ else _) = _
    by_cases hi : ∀ i, Inside L r (A₁ i) (group ha A₁ M i)
    · simp only [he,hi,implies_true,true_and,J,X,Y,mul_ite,mul_zero,Depot.full ha e Z A₁ M _ _ _ _ hi]
    simp only [hi,false_and,and_false,ite_false,weight_zero hi,ite_self,mul_zero]
  rw [Anvil.mass,ite_eq_right he,mul_zero]
  have h₁ (M : G → Vec Space a) : ¬ Both L h r s H b D ε k W I π (fill ha e Z A₁ M) G :=
    fun hp => he (((criterion ha e F.step hr M).mp hp).1)
  simp only [sliceMass,ite_eq_right (h₁ _),lintegral_zero]

lemma mass (F : Fit ha v C R L h r s A H) (l : ℕ)
    (hr : Witness L h r s H b D ε k W I G σ Z A₁ τ Q) (π : Perm (Fin n)) :
    let Y := Depot.head σ k G Z A₁
    Side.inner ha L W G σ Z A₁ (sliceMass v L h r s H b D ε l k W I G) π =
      outer v L h l σ k G Z A₁ * Anvil.mass ha v L h r s H ε l Z
        (origins I Q) (terminals k I τ Q) G Y (endAt σ k Y) σ π := by
  by_cases he : Aligned k W G σ π
  · rw [Side.inner,dite_eq_left he]
    exact row F he l hr
  have hn : ¬Agree G σ π := fun hg => he ⟨hr.1.sub,hg⟩
  simp [Side.inner,he,Anvil.mass,Lane.Legal,hn]

lemma no_mass (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (l : ℕ)
    (hr : ¬ ∃ τ Q, Witness L h r s H b D ε k W I G σ Z A₁ τ Q) (π : Perm (Fin n)) :
    Side.inner ha L W G σ Z A₁ (sliceMass v L h r s H b D ε l k W I G) π = 0 := by
  unfold Side.inner
  split
  · rename_i he
    have h₀ (M) : ¬ Both L h r s H b D ε k W I π (fill ha he Z A₁ M) G :=
      fun hp => hr ⟨π,_,view ha he Z A₁ M,hp⟩
    simp only [sliceMass,ite_eq_right (h₀ _),lintegral_zero]
  rfl

end Bulk.Smith
