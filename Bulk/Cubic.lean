-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for two families of coordinate planes in the three-dimensional torus.
module

public import Mathlib

/-! # A cubic current with independent edges in the two families of planes

The two edges to the same neighbour in the second direction can carry
different masks. The first family consists of the xy planes and the
second of the zy planes. Both share the vertices.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace Bulk.Cubic

inductive Dir : Type
  | east
  | north
  | up
  | along
  deriving DecidableEq

instance : Fintype Dir where
  elems := {.east, .north, .up, .along}
  complete x := by cases x <;> simp

abbrev Vertex (n : ℕ) := ZMod n × ZMod n × ZMod n

abbrev Edge (n : ℕ) := Vertex n × Dir

section

variable {n : ℕ}

def target (e : Edge n) : Vertex n :=
  match e.2 with
  | .east => (e.1.1+1,e.1.2)
  | .north | .along => (e.1.1,e.1.2.1+1,e.1.2.2)
  | .up => (e.1.1,e.1.2.1,e.1.2.2+1)

def twist (n : ℕ) (e : Edge n) : ℝ :=
  match e.2 with
  | .east => 1 / (n : ℝ)
  | _ => 0

def supDist (x y : Vertex n) : ℕ :=
  max (x.1 - y.1).valMinAbs.natAbs
    (max (x.2.1 - y.2.1).valMinAbs.natAbs (x.2.2 - y.2.2).valMinAbs.natAbs)

abbrev Mask (n : ℕ) := Edge n → Bool

def ErasureBound (p : ℝ) (μ : Measure (Mask n)) : Prop :=
  ∀ S : Finset (Edge n), μ.real {m | ∀ e ∈ S, m e = true} ≤ p ^ S.card

end

/-- The outcomes of `M` coins on every edge. All outcomes have the same probability. -/
abbrev Coins (n M : ℕ) : Type := Edge n → Fin M → Bool

variable {n M : ℕ} [NeZero n]

/-- The number `X_e` of heads on an edge that is not erased, and zero on an erased edge. -/
def current (m : Mask n) (l : Coins n M) (e : Edge n) : ℤ :=
  if m e then 0 else ∑ j, if l e j then 1 else 0

/-- The divergence of a current, outgoing minus incoming. -/
def divergence (X : Edge n → ℤ) (x : Vertex n) : ℤ :=
  ∑ e, ((if e.1 = x then X e else 0) - if target e = x then X e else 0)

/-- The horizontal currentTransport `H = ∑_e h_e X_e`. -/
def currentTransport (X : Edge n → ℤ) : ℝ := ∑ e, twist n e * X e

/-- The mean over the coins. -/
def coinMean (f : Coins n M → ℝ) : ℝ := (∑ l, f l) / Fintype.card (Coins n M)

open Classical in
/-- The probability `p_d` that the divergence of the current is `d`. -/
def divLaw (M : ℕ) (m : Mask n) (d : Vertex n → ℤ) : ℝ :=
  coinMean fun l : Coins n M => if divergence (current m l) = d then 1 else 0

open Classical in
/-- The overlap `∑_d √(p_d p_{d+s})` with `s = δ_a - δ_b`. -/
def currentAffinity (M : ℕ) (m : Mask n) (a b : Vertex n) : ℝ :=
  ∑ d ∈ Finset.univ.image fun l : Coins n M => divergence (current m l),
    √(divLaw M m d * divLaw M m (d + Pi.single a 1 - Pi.single b 1))

open Classical in
/-- The mean conditional variance `E Var(H | D)` at a given mask. -/
def condVariance (M : ℕ) (m : Mask n) : ℝ :=
  coinMean fun l : Coins n M => (currentTransport (current m l) -
    (∑ l' : Coins n M with divergence (current m l') = divergence (current m l),
      currentTransport (current m l')) /
        (Finset.univ.filter fun l' : Coins n M =>
          divergence (current m l') = divergence (current m l)).card) ^ 2

namespace Currents

/-- The number of outcomes. -/
def total (n M : ℕ) [NeZero n] : ℝ := Fintype.card (Coins n M)

lemma total_pos : 0 < total n M := Nat.cast_pos.2 Fintype.card_pos

open Classical in
/-- The mean currentTransport in a sector. -/
def sectorMean (M : ℕ) (m : Mask n) (d : Vertex n → ℤ) : ℝ :=
  (∑ l' : Coins n M with divergence (current m l') = d, currentTransport (current m l')) /
    (Finset.univ.filter fun l' : Coins n M => divergence (current m l') = d).card

lemma condVariance_eq (m : Mask n) : condVariance M m = (total n M)⁻¹ * ∑ l : Coins n M,
    (currentTransport (current m l) - sectorMean M m (divergence (current m l))) ^ 2 := by
  rw [condVariance, coinMean, total, div_eq_inv_mul]
  rfl

end Currents
end Bulk.Cubic
