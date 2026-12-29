module

public import Bulk.LaneValue

/-! # Four destinations for every pair of endpoints near one site -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lane
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}


def Near (L B : ℝ) (O : Point → Space) (z : Point) (x : Space) :=
  torusNorm L (x-O z) < B

structure Sites (L B t : ℝ) (Z : Finset Point) (O : Point → Space) : Prop where
  unique : ∀ z ∈ Z, ∀ w ∈ Z, ∀ x, Near L (2*B) O z x → Near L (2*B) O w x → z = w
  move : ∀ z ∈ Z, ∀ d, torusNorm L (O (target z d)-O z) ≤ 20*B
  span : 45*B ≤ t

variable {Z : Finset Point} {O : Point → Space} {z₁ z₂ : Point}

def home (L B : ℝ) (Z : Finset Point) (O : Point → Space) (x : Space) :=
  if he : ∃ z ∈ Z, Near L (2*B) O z x then he.choose else 0

lemma Sites.place (hs : Sites L B t Z O) (hz : z₁ ∈ Z) (hx : Near L (2*B) O z₁ x) :
    home L B Z O x = z₁ := by
  have he : ∃ z ∈ Z, Near L (2*B) O z x := ⟨_,hz,hx⟩
  rw [home,dite_eq_left he]
  exact hs.unique _ he.choose_spec.1 _ hz _ he.choose_spec.2 hx

lemma Sites.reach (hs : Sites L B t Z O) (hz : z₁ ∈ Z) (hw : z₂ ∈ Z) (d e : Way)
    (he : target z₁ d = target z₂ e) (hx : Near L (2*B) O z₁ x)
    (hy : Near L (3*B) O z₂ y) : torusNorm L (y-x) ≤ t := by
  have h₁ := hs.move z₁ hz d
  have h₂ := hs.move z₂ hw e
  rw [← he,Choice.torusNorm_sub_comm] at h₂
  unfold Near at hx hy
  rw [Choice.torusNorm_sub_comm] at hx
  linarith only [hx,hy,hs.span,h₁,h₂,triangle L y (O z₂) x,
    triangle L (O z₂) (O (target z₁ d)) x,triangle L (O (target z₁ d)) (O z₁) x]

end Bulk.Lane
