-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for the high-density unit disk project on Lean 4.36.0.
module

public import BoseGas2D.Model

/-!
# Auxiliary definitions for the planar current estimates and the interaction
-/

@[expose] public section
noncomputable section

/-!
# Phase observations on the square torus

The objects of Theorem 2.1: the torus `(ℤ/nℤ)²` with edges oriented east and north, gradients,
the sup distance, random erasure masks, and symmetric errors on the edges that are independent given the
mask.
All phases are measured in turns, so they live in `ℝ/ℤ`.
-/

section

open MeasureTheory

namespace BoseGas2D.Planar

/-- The two positive coordinate directions. -/
inductive Dir : Type
  | east
  | north
  deriving DecidableEq

instance : Fintype Dir where
  elems := {.east, .north}
  complete x := by cases x <;> simp

/-- Vertices of the square torus. A face is named by its south-west corner. -/
abbrev Vertex (n : ℕ) : Type := ZMod n × ZMod n

/-- An edge is given by its starting point and its direction. -/
abbrev Edge (n : ℕ) : Type := Vertex n × Dir

variable {n : ℕ}

/-- The end point of an edge. -/
def target (e : Edge n) : Vertex n :=
  match e.2 with
  | .east => (e.1.1 + 1, e.1.2)
  | .north => (e.1.1, e.1.2 + 1)

/-- The gradient `θ_v - θ_u` on an edge `(u,v)`. -/
def grad {A : Type*} [AddCommGroup A] (θ : Vertex n → A) (e : Edge n) : A :=
  θ (target e) - θ e.1

/-- The field `h`: `1/n` on eastward edges and zero on northward edges. -/
def twist (n : ℕ) (e : Edge n) : ℝ :=
  match e.2 with
  | .east => 1 / (n : ℝ)
  | .north => 0

/-- The sup distance on the torus. -/
def supDist (x y : Vertex n) : ℕ :=
  max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs

/-- The function `e(s) = exp(2πis)` on phases measured in turns. -/
def eTurn (s : UnitAddCircle) : ℂ := (AddCircle.toCircle s : ℂ)

/-- A mask marks the erased edges by `true`. -/
abbrev Mask (n : ℕ) : Type := Edge n → Bool

/-- Condition (2.1): a prescribed set `S` of edges is erased with probability at most `p^|S|`.
The entries of the mask need not be independent. -/
def ErasureBound (p : ℝ) (μ : Measure (Mask n)) : Prop :=
  ∀ S : Finset (Edge n), μ.real {m | ∀ e ∈ S, m e = true} ≤ p ^ S.card

/-- The laws `ν e b` of the error on the edge `e` with mask entry `b`: symmetric, with a density,
carried by `[-1/2,1/2]`, and with second moment at most `σ²` on edges that are not erased. -/
structure ErrorLaw (σ : ℝ) (ν : Edge n → Bool → Measure ℝ) : Prop where
  prob : ∀ e b, IsProbabilityMeasure (ν e b)
  density : ∀ e b, ν e b ≪ volume
  support : ∀ e b, ν e b (Set.Icc (-1 / 2) (1 / 2))ᶜ = 0
  symm : ∀ e b, (ν e b).map (fun s => -s) = ν e b
  second_moment : ∀ e, ∫ s, s ^ 2 ∂(ν e false) ≤ σ ^ 2

/-- Given the mask, the errors on the edges are independent. -/
def errorMeasure [NeZero n] (ν : Edge n → Bool → Measure ℝ) (m : Mask n) : Measure (Edge n → ℝ) :=
  Measure.pi fun e => ν e (m e)

/-- The observation `Y = ∇θ + t h + ξ` modulo one. -/
def observation (θ : Vertex n → UnitAddCircle) (t : ℝ) (ξ : Edge n → ℝ) (e : Edge n) :
    UnitAddCircle :=
  grad θ e + ((t * twist n e : ℝ) : UnitAddCircle) + (ξ e : UnitAddCircle)

/-- The expectation of a test over the mask and the errors, at given phases and twist. -/
def expectation [NeZero n] (μ : Measure (Mask n)) (ν : Edge n → Bool → Measure ℝ)
    (θ : Vertex n → UnitAddCircle) (t : ℝ) (W : (Edge n → UnitAddCircle) → Mask n → ℂ) : ℂ :=
  ∫ m, ∫ ξ, W (observation θ t ξ) m ∂(errorMeasure ν m) ∂μ

end BoseGas2D.Planar

end

/-!
# The two conclusions of Theorem 2.1
-/

section

open MeasureTheory

namespace BoseGas2D.Planar

/-- The conclusion of the first part of Theorem 2.1: a test `W` of modulus at most one, invariant
under gradients and turning with the twist, whose mean is `w e(t)` with a real `w ≥ 1/2`. -/
def HasWindingTest {n : ℕ} [NeZero n] (μ : Measure (Mask n)) (ν : Edge n → Bool → Measure ℝ) :
    Prop :=
  ∃ W : (Edge n → UnitAddCircle) → Mask n → ℂ,
    (∀ m, Measurable fun Y => W Y m) ∧ (∀ Y m, ‖W Y m‖ ≤ 1) ∧
    (∀ φ Y m, W (Y + grad φ) m = W Y m) ∧
    (∀ (t : ℝ) Y m, W (fun e => Y e + ((t * twist n e : ℝ) : UnitAddCircle)) m =
      eTurn (t : UnitAddCircle) * W Y m) ∧
    ∃ w : ℝ, 1 / 2 ≤ w ∧ ∀ θ t, expectation μ ν θ t W = w * eTurn (t : UnitAddCircle)

/-- The conclusion of the second part of Theorem 2.1 for the sites `a`, `b`: a test `U` of modulus at
most one that turns with the phase difference, uses only observations and mask in the ball of radius
`C (1 + dist(a,b))` about `a`, and has, without twist, the mean `u e(θ_b - θ_a)` with a real
`u ≥ c (1 + dist(a,b))^(-α)`. An edge is in the ball if its starting point is. -/
def HasOpenTest {n : ℕ} [NeZero n] (μ : Measure (Mask n)) (ν : Edge n → Bool → Measure ℝ)
    (α c C : ℝ) (a b : Vertex n) : Prop :=
  ∃ U : (Edge n → UnitAddCircle) → Mask n → ℂ,
    (∀ m, Measurable fun Y => U Y m) ∧ (∀ Y m, ‖U Y m‖ ≤ 1) ∧
    (∀ φ Y m, U (Y + grad φ) m = eTurn (φ b - φ a) * U Y m) ∧
    (∀ Y Y' m m', (∀ e : Edge n, (supDist e.1 a : ℝ) ≤ C * (1 + supDist a b) →
      Y e = Y' e ∧ m e = m' e) → U Y m = U Y' m') ∧
    ∃ u : ℝ, c * (1 + (supDist a b : ℝ)) ^ (-α) ≤ u ∧
      ∀ θ, expectation μ ν θ 0 U = u * eTurn (θ b - θ a)

end BoseGas2D.Planar

end

section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

/-- The interactions of the paper: measurable, nonnegative, radial, of finite range, nonzero on a set
of positive area. The value `+∞` is allowed, as for a hard disk. `Measurable` means Borel measurable: a
Lebesgue measurable interaction agrees with a Borel one outside a set of area zero, and this gives the
same gas. -/
structure IsRepulsive (v : ℝ → ℝ≥0∞) : Prop where
  measurable : Measurable v
  finite_range : ∃ R : ℝ, ∀ r, R < r → v r = 0
  nonzero : volume {x : Plane | v ‖x‖ ≠ 0} ≠ 0

end BoseGas2D.Gas

end
