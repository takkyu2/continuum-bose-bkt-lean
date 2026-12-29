module

public import Bulk.RailSector

/-! # Optimizing a phase prediction once for each divergence -/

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
variable {D : Board ι k} {z : Space} {A : Reading D z}
    {κ : Kept m M ↪ ι} {w : ι → Way → Bool → ℝ}


def outcome (m : Mask k) (u : Coins k M) := divergence (current m u)

def group (m : Mask k) (M : ℕ) (d : Vertex k → ℤ) :=
  univ.filter (fun u : Coins k M => outcome m u = d)

def test (A : Reading D z) (t : ℝ) (f : ℝ → ℝ) (σ : Perm ι) :=
  ENNReal.ofReal (f (t + reading A σ))

lemma Pick.loss (h : Pick D π c κ) (A : Reading D z) {a : ι → Bool}
    (hu : mass D r π c a ≠ 0)
    (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) (t : ℝ) (d : Vertex k → ℤ)
    (hr : ∃ u : Coins k M, outcome m u = d) (g : ℝ)
    (hg : ∀ b : ℝ, ∑ v ∈ group m M d, f (Phase.flux z (current m v) - g) ≤
                   ∑ v ∈ group m M d, f (Phase.flux z (current m v) - b)) :
    (∑ v ∈ group m M d, ENNReal.ofReal (f (Phase.flux z (current m v) - g))) ≤
      ∑ v ∈ group m M d, average D π c (write κ a v) (test A t f) := by
  obtain ⟨u,h₀⟩ := hr
  let F := fun (v : Coins k M) (σ : Perm ι) => ENNReal.ofReal
    (f (t+(reading A σ + (Phase.flux z (current m v) - Phase.flux z (current m u)))))
  have he (v) (hv : v ∈ group m M d) :
      average D π c (write κ a v) (test A t f) = average D π c (write κ a u) (F v) :=
    h.average_eq A a (show outcome m v = outcome m u from
      (mem_filter.mp hv).2.trans h₀.symm) (fun x => ENNReal.ofReal (f (t+x)))
  rw [sum_congr rfl he,sum_average]
  have hw : Allow D π c (write κ a u) := allowed (r:=r) ((h.fair a u).trans_ne hu)
  refine min_average D π c _ hw _ _ fun σ => ?_
  unfold F
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hf _),← ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => hf _)]
  apply ENNReal.ofReal_le_ofReal
  refine (hg (Phase.flux z (current m u)-t-reading A σ)).trans (le_of_eq ?_)
  exact sum_congr rfl fun _ _ => congrArg f (by ring)

end Bulk.Rail
