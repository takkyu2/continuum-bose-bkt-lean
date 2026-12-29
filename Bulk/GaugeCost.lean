module

public import Bulk.GaugeSplit

/-! # Measurability and monotonicity of the finite mask test -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gauge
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


def onSet (J : Point → Prop) (F : Finset (Vertex g)) :=
  if Dial.erase g J = F then (1:ℝ≥0∞) else 0

lemma flag_meas {Ω : Type} [MeasurableSpace Ω] (J : Ω → Point → Prop)
    (hj : ∀ i, MeasurableSet {x | J x i}) (F : Finset (Vertex g)) :
    Measurable fun x => onSet (J x) F := by
  apply Measurable.ite _ measurable_const measurable_const
  have he (x : Ω) : Dial.erase g (J x) = F ↔ ∀ i : Vertex g, (J x (Rail.index i) ↔ i ∈ F) := by
    simp [Finset.ext_iff,Dial.erase]
  simp only [he,Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i ∈ F
  · simp only [hi,iff_true];exact hj _
  simp only [hi,iff_false]
  exact (hj _).compl

lemma finite_sum (g : ℕ) [NeZero g] (J : Point → Prop) (f : Finset (Vertex g) → ℝ≥0∞) :
    (∑ F, f F * onSet J F) = f (Dial.erase g J) := by
  simp [onSet,mul_ite]

def test (g : ℕ) [NeZero g] (obs : Bulk.Test p) (η : ℝ) (L h B r u H b D P₀ : ℝ)
    (c k : ℕ) (W : Finset (Fin n)) (π : Perm (Fin n)) (Q : Paths n j) :=
  debit g obs η (poor L h B r u H b D c k W (Avenue.center P₀) π Q)

lemma test_meas (g : ℕ) [NeZero g] (obs : Bulk.Test p) (η L h B r u H b D P₀ : ℝ)
    (c k : ℕ) (W : Finset (Fin n)) (π : Perm (Fin n)) :
    Measurable (test (j:=j) g obs η L h B r u H b D P₀ c k W π) := by
  let J := poor (j:=j) L h B r u H b D c k W (Avenue.center P₀) π
  let f := fun F : Finset (Vertex g) => ENNReal.ofReal (worstMean η F obs.budget)
  change Measurable (fun Q => f (Dial.erase g (J Q)))
  simp_rw [← finite_sum g _ f]
  exact Finset.measurable_fun_sum _ fun F _ =>
    measurable_const.mul (flag_meas J (fun _ => poor_meas ..) F)

end Bulk.Gauge
