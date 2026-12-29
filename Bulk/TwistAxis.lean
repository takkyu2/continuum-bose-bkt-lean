module

public import Bulk.TwistSlice
public import Bulk.TwistFlip
public import Bulk.TwistStack

/-! # Select a stack for each component of the imposed twist -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal

variable {n M : ℕ} [NeZero n] {p d : ℝ}

open Bulk.Cubic Layers BoseGas2D.Gas.Phase

def layer (a : Fin 3) (i : ZMod n) : Layer n := (decide (a=2), i)

def view (a : Fin 3) (i : ZMod n) (e : Planar.Edge n) : Edge n :=
  edge (layer a i) (if a=1 then flipEdge n e else e)

omit [NeZero n] in
theorem view_inj (a : Fin 3) : Function.Injective (Function.uncurry (view (n:=n) a)) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ h
  have he := (edges n).injective (a₁ := (layer a i, if a=1 then flipEdge n e else e))
    (a₂ := (layer a j, if a=1 then flipEdge n f else f)) h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hij : i = j := congrArg Prod.snd h₁
  exact Prod.ext hij (by by_cases ha : a=1 <;> simpa [ha] using h₂)

def pole (z : Space) (a : Fin 3) : Gas.Plane :=
  let u : Gas.Plane := WithLp.toLp 2 ![if a = 2 then z 2 else z 0,z 1]
  if a = 1 then flipPlane u else u

@[simp] theorem component (z : Space) (a : Fin 3) : pole z a 0 = z a := by
  fin_cases a <;> rfl

theorem to_layer {z : Space} {a : Fin 3} {q : ℝ} (i : ZMod n) (m : Mask n)
    (h : damp M (pole z a) (m ∘ view a i) q) :
    damp M (slice z (layer a i)) (restrict m (layer a i)) q := by
  fin_cases a
  · exact h
  · exact flip_damp _ h
  · exact h

end Bulk.Vector
