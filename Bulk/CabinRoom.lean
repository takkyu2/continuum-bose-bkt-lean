module

public import Bulk.CabinSelf

/-! # Confining one string while retaining heat estimates -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cabin
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)


def Inside (L r : ℝ) (x : Space) (P : Paths n j) :=
  ∀ i u, torusNorm L (P i u - x) ≤ r

lemma inside_meas {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Space} {p : Ω → Paths n j}
    (hf : Measurable f) (hp : Measurable p) (L r : ℝ) :
    MeasurableSet {z | Inside L r (f z) (p z)} := by
  simp only [Inside,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun u =>
    measurableSet_le ((Choice.measurable_torusNorm L).comp
      ((show Measurable fun z => p z i u by fun_prop).sub hf)) measurable_const

def room (ha : a+1 = (k+1)*(j+1)) (L h r : ℝ) (x y : Space) :=
  (free ha L h x y).restrict {P | Inside L r x P}

lemma room_le (ha : a+1 = (k+1)*(j+1)) (L h r : ℝ) (x y : Space) :
    room ha L h r x y ≤ free ha L h x y := Measure.restrict_le_self

lemma room_ae (ha : a+1 = (k+1)*(j+1)) (L h r : ℝ) (x y : Space) :
    ∀ᵐ P ∂room ha L h r x y, Inside L r x P :=
  ae_restrict_mem (inside_meas measurable_const measurable_id L r)

lemma room_smooth (ha : a+1 = (k+1)*(j+1)) (hh : 0 < h) (hs : 0 < s)
    (hl : 2*√s < L) (ht : s ≤ duration h a / 2) (r : ℝ) (x y : Space) :
    Smooth L h (crest s) x y (room ha L h r x y) := by
  intro i v u hu z
  exact (lintegral_mono' (room_le _ _ _ _ _ _) le_rfl).trans
    (smooth ha hh hs hl ht x y i v u hu z)

lemma triangle (L : ℝ) (x y z : Space) :
    torusNorm L (x-z) ≤ torusNorm L (x-y) + torusNorm L (y-z) := by
  have := Survive.torusNorm_add_le L (x-y) (y-z)
  rwa [sub_add_sub_cancel] at this

end Bulk.Cabin
