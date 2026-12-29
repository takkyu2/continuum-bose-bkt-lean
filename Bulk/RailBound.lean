module

public import Bulk.RailAssign

/-! # A transport inequality for a weighted table of physical matchings -/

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


def bits (D : Board ι k) (r : ℝ) (π : Perm ι) (M : ℕ) (f : Mask k → ℝ) :=
  avg (Route.draw (palette D r π)) fun c => f (flag D π M c)

def vacant (S : Finset (Vertex k)) (m : Mask k) := mark (∀ x ∈ S, ∀ d : Dir, m (x,d) = true)

lemma Bounded.law (h : Bounded D r) (π : Perm ι) :
    UnitLaw (Route.draw (palette D r π)) := Route.draw_unit fun i => h.unit _ _

lemma Bounded.transport (h : Bounded D r) (obs : Bulk.Test M) (A : Reading D obs.z)
    (hj : ∀ x y : Vertex k, obs.jump x y = 0) (t : ℝ) :
    (∑ π, total D π * ENNReal.ofReal (Rail.bits D r π M obs.budget)) ≤
      ∑ π, total D π * test A t obs.pay π := by
  rw [← h.identity (test A t obs.pay)]
  refine sum_le_sum fun π _ => ?_
  have hh := h.law π
  rw [Rail.bits,avg,ENNReal.ofReal_sum_of_nonneg (fun c _ => mul_nonneg (hh.nn c) (obs.pos _)),
    mul_sum]
  refine sum_le_sum fun c _ => ?_
  obtain ⟨κ,hκ⟩ := allocate D π c M
  rw [ENNReal.ofReal_mul (hh.nn c),← mul_assoc,← h.bits]
  exact hκ.weighted obs A hj t r

lemma Bounded.sparse (h : Bounded D r) {l : ℕ} (ht : Route.Tail M l r p)
    (S : Finset (Vertex k)) (he : ∀ x ∈ S, Supply D π l x) :
    Rail.bits D r π M (fun m => mark (∀ x ∈ S, ∀ d : Dir, m (x,d) = true)) ≤ p^S.card := by
  have hs : ∀ z ∈ S.image index, Route.Ready (location D π) (palette D r π) r l z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact h.ready (he x hx)
  have hg := Route.short_est (Route.independent (w:=palette D r π) (fun _ => h.unit _ _))
    h.le ht hs
  rw [card_image_of_injective _ index_inj] at hg
  refine le_trans ((h.law π).chance_mono (p:=fun c => ∀ x ∈ S, ∀ d : Dir,
    flag D π M c (x,d) = true) ?_) hg
  intro c hc z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact (disabled D π M c (x,.east)).mp (hc x hx _)

end Bulk.Rail
