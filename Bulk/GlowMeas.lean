module

public import Bulk.GlowSum
public import Bulk.FlagProbabilityMeasurable

/-! # Measurability of the paid and discarded populations -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Glow
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D : ℝ}
    {P Q : Arms n j} {B : Place n}
    {i t : Fin n} {A E σ : Finset (Fin n)}


open FlagProbability

variable [NeZero X.N] {Ω : Type*} [MeasurableSpace Ω] {a e : Ω → Arms n j} {b : Ω → Place n}

omit [NeZero X.N] in
lemma box_meas (ha : Measurable a) (x : Cell X.N) :
    Measurable fun u => ((box X (a u) x).card:ℝ) := by
  unfold box
  refine FlagProbability.measurable_card_filter fun i => ?_
  have hi : Measurable fun u => a u i 0 := by fun_prop
  exact hi (Removal.measurableSet_boxOf X.L X.N {x})

lemma ready_meas (hv : Measurable X.v) (ρ c C : ℝ) (ha : Measurable a) (he : Measurable e)
    (hb : Measurable b) (x : Cell X.N) :
    MeasurableSet {u | ready X ρ c C (a u) (e u) (b u) x} := by
  refine (measurableSet_isReserved hv ρ X.L X.h X.r₀ (X.ν/2) c C X.m x ha he hb).inter
    (measurableSet_le (box_meas (X:=X) ha x)
      ((FlagProbability.measurable_card_filter fun i => ?_).add_const _))
  have hi : Measurable fun u => a u i 0 := by fun_prop
  exact (hi (Removal.measurableSet_boxOf X.L X.N {x})).inter
    (FlagProbability.measurableSet_isStrong hv _ _ _ _ _ _ i ha he hb)

lemma bill_meas (hv : Measurable X.v) (ρ c C δ : ℝ) (ha : Measurable a) (he : Measurable e)
    (hb : Measurable b) (x : Cell X.N) :
    Measurable fun u => bill X ρ c C δ (a u) (e u) (b u) x :=
  Measurable.const_add (Measurable.ennreal_ofReal (Measurable.ite
    (ready_meas hv ρ c C ha he hb x).compl (box_meas (X:=X) ha x) measurable_const)) _

def firsts (hj : 2*(j+1) ≤ J) (w : Legs n J) := fun i => firstArm hj (w i)
def seconds (hj : 2*(j+1) ≤ J) (w : Legs n J) := fun i => secondArm hj (w i)
def ends (hj : 2*(j+1) ≤ J) (w : Legs n J) := fun i => secondAnchor hj (w i)

lemma parts (n : ℕ) (hj : 2*(j+1) ≤ J) :
    Measurable (firsts (n:=n) hj) ∧ Measurable (seconds (n:=n) hj) ∧ Measurable (ends (n:=n) hj) := by
  unfold firsts seconds ends firstArm secondArm secondAnchor
  exact ⟨by fun_prop,by fun_prop,by fun_prop⟩

omit [NeZero X.N] in
lemma box_eq (hj : 2*(j+1) ≤ J) (w : Legs n J) (x : Cell X.N) :
    (box X (firsts hj w) x).card = boxCount X.L X.N {x} (fun i => w i 0) := by
  simp only [box,boxCount,Finset.mem_singleton]
  rfl

end Bulk.Glow
