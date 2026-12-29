module

public import Bulk.WalkDue

/-! # A joint probability bound absorbs the losses incurred by the expansion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Walk
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}


abbrev Risk (n j : ℕ) := Finset (Fin n) → Perm (Fin n) → Paths n j → Point → Prop

def Event (F : Risk n j) :=
  ∀ W π z, MeasurableSet {P | F W π P z}

def Loss (F : Risk n j) (I : Finset Point) : Test n j :=
  fun W π P => miss (F W π P) I

def Due (K : ℝ≥0∞) (F : Risk n j) (I : Finset Point) : Test n j :=
  fun W π P => due K (F W π P) I

variable {F : Risk n j}

lemma Event.miss (he : Event F) (I : Finset Point) : Detect (Loss F I) := by
  intro W π
  exact Measurable.ite (Survive.measurableSet_forall_mem I (he W π)) measurable_const measurable_const

lemma Event.due (he : Event F) (K : ℝ≥0∞) (I : Finset Point) : Detect (Due K F I) := by
  intro W π
  exact Finset.measurable_fun_prod I fun z _ => Measurable.ite (he W π z) measurable_const measurable_const

lemma failure (he : Event F) (I : Finset Point)
    (hf : ∀ S ⊆ I, mean hv hL T α (Loss F S) ≤ V^S.card * U) (K : ℝ≥0∞) :
    mean hv hL T α (Due K F I) ≤ (V+K)^I.card * U := by
  refine le_trans (mono hv hL T α (F:=Due K F I)
    (R:=fun W π P => ∑ S ∈ I.powerset, K^(I \ S).card * Loss F S W π P)
    (fun W π P => spread (F W π P) I K)) ?_
  rw [linear hv hL T α (fun S => K^(I \ S).card) I.powerset (Loss F) he.miss,← powers I K V,sum_mul]
  refine sum_le_sum fun S hs => ?_
  rw [mul_assoc]
  exact mul_le_mul_right (hf _ (mem_powerset.mp hs)) _

end Bulk.Walk
