module

public import Bulk.SideInner

/-! # Disintegrating one permutation on the common exterior coordinates -/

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


abbrev Law (L : ℝ) (n j : ℕ) : Measure (Paths n j) := Measure.pi fun _ => cellLegs L j

lemma frame (ha : a+1 = (k+1)*(j+1)) (L : ℝ) (G : Finset (Fin n))
    {F : (G → Paths (k+1) j) → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ X : Front G k → Leg j, F (fun i u => X (i,u)) ∂Measure.pi fun _ => cellLegs L j) =
      ∫⁻ X : G → Space, ∫⁻ M : G → Vec Space a, F (group ha X M)
        ∂Measure.pi (fun _ => volumeRow L a) ∂Measure.pi fun _ => box L := by
  have he := (blocks_preserve ha L).comp (Unfold.measurePreserving_cons
    (fun _ : Fin (a+1) => box L))
  refine Eq.trans ?_ (Unfold.lintegral_pi_prod he hf)
  exact (lintegral_pi_pi (ν:=cellLegs L j) F).symm

lemma chart (ha : a+1 = (k+1)*(j+1)) (L : ℝ)
    {F : Perm (Fin n) → Paths n j → ℝ≥0∞} (hf : Measurable (F π)) (e : Aligned k W G σ π) :
    (∫⁻ P, F π P ∂Law L n j) =
      ∫⁻ Z, ∫⁻ X, inner ha L W G σ Z X F π
        ∂Measure.pi (fun _ => box L) ∂Law L (spare σ k G).card j := by
  rw [Law,Keel.decompose (line e) hf]
  refine lintegral_congr fun Z => ?_
  have he : Measurable (lay (j:=j) e Z) := by
    refine measurable_pi_iff.mpr fun i => ?_
    unfold lay
    simp only [Function.comp_apply]
    cases (line e).symm i <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  simp only [inner,dite_eq_left e]
  exact frame ha L G (F:=fun A => F π (lay e Z A)) (hf.comp he)

lemma chart_sum (ha : a+1 = (k+1)*(j+1)) (L : ℝ) (W G : Finset (Fin n)) (σ : Perm (Fin n))
    {F : Perm (Fin n) → Paths n j → ℝ≥0∞} (hf : ∀ π, Measurable (F π)) (π : Perm (Fin n)) :
    (if Aligned k W G σ π then ∫⁻ P, F π P ∂Law L n j else 0) =
      ∫⁻ Z, ∫⁻ X, inner ha L W G σ Z X F π
        ∂Measure.pi (fun _ => box L) ∂Law L (spare σ k G).card j := by
  by_cases he : Aligned k W G σ π
  · rw [ite_eq_left he];exact chart ha L (hf π) he
  simp [inner,he]

end Bulk.Side
