module

public import Bulk.RouteEstimate
public import Bulk.ChoiceWind
public import Bulk.TwistMask

/-! # A virtual grid vertex between each pair of matched endpoints -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rail
open Wire Classical Finset Bulk.Cubic Choice
open Route (Way Paint)
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k M : ℕ} [NeZero k]
    {m : Mask k} {π σ τ : Perm ι} {c : ι → Paint} {a b : ι → Bool}
    {u v : Coins k M} {i j : ι} {r p : ℝ}


def direction : Way ≃ Dir := Fintype.equivOfCardEq (by
  rw [Route.ways]
  change 4 = @Finset.card Dir {.east,.north,.up,.along}
  decide)

structure Board (ι : Type) (k : ℕ) where
  home : ι → Vertex k
  start : ι → Prop
  stop : Vertex k → ι → Prop
  val : ι → ι → ℝ≥0∞
  back : Perm ι → ℝ≥0∞
  same : ∀ π σ, (∀ i, ¬start i → π i = σ i) → back π = back σ

def site (D : Board ι k) (i : ι) (d : Way) (b : Bool) :=
  endOf (D.home i,direction d) b

def Valid (D : Board ι k) (i j : ι) (d : Way) (b : Bool) :=
  D.start i ∧ D.stop (site D i d b) j

def Capable (D : Board ι k) (i j : ι) := ∀ d b, Valid D i j d b

structure Bounded (D : Board ι k) (r : ℝ) : Prop where
  pos : 0 < r
  le : r ≤ 1
  upper : ∀ i j, D.val i j ≤ 1
  lower : ∀ i j d b, Valid D i j d b → ENNReal.ofReal (8*r) ≤ D.val i j

def move (z : Space) (k : ℕ) (d : Way) (b : Bool) :=
  point z (cellStep (direction d) b) / k

structure Reading (D : Board ι k) (z : Space) where
  cost : ι → ι → ℝ
  entry : ι → ℝ
  exit : Vertex k → ι → ℝ
  split : ∀ i j d b, Valid D i j d b →
    cost i j = entry i + move z k d b + exit (site D i d b) j

def reading {D : Board ι k} {z : Space} (A : Reading D z) (π : Perm ι) :=
  ∑ i, A.cost i (π i)

def total (D : Board ι k) (π : Perm ι) := D.back π * ∏ i, D.val i (π i)

def price (D : Board ι k) (r : ℝ) (i j : ι) (d : Way) (b : Bool) :=
  if Valid D i j d b then r/(D.val i j).toReal else 0

def ticket (D : Board ι k) (r : ℝ) (i j : ι) : Paint → Bool → ℝ
  | some d, b => price D r i j d b
  | none, _ => (1-∑ d, ∑ b, price D r i j d b)/2

def odds (D : Board ι k) (r : ℝ) (i j : ι) (e : Paint) := ∑ b, ticket D r i j e b

end Bulk.Rail
