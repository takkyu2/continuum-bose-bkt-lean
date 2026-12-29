module

public import Bulk.SpurOpen
public import Bulk.RelayMove

/-! # A shift of the divergence pays for one of the two cuts -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Spur
open Bulk.Rail
open Wire Classical Finset Bulk.Cubic Choice
open Route (Way Paint)
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k M : ℕ} [NeZero k]
    {m : Mask k} {π σ τ : Perm ι} {c : ι → Paint} {a b : ι → Bool}
    {u v : Coins k M} {i j : ι} {r p : ℝ}
variable {D : Board ι k} {z : Space} {A : Reading D z}
    {κ : Kept m M ↪ ι} {w : ι → Way → Bool → ℝ}
variable {x y : Vertex k} {s : ℝ}


open Relay (av av_mono av_add av_mul mul_av av_const)

variable {X Y : Type} [Fintype X] {P Q : X → Y} {ω : Relay.Pair X} {f g : X → ℝ}

lemma fee (hs : 0 < s) (h : av (fun x => f x * f x) ≤ 1/s^2)
    (hg : ∀ x, g x = 0 ∨ g x = 1) :
    s^2 * av (fun x => f x * g x) ≤ s^2/4 + av g := by
  have he := av_mono (f:=fun x => s^2*(f x * g x))
    (g:=fun x => (s^2/2)^2 * (f x * f x) + g x) fun x => by
      rcases hg x with h₁|h₁
      · rw [h₁,mul_zero,mul_zero,add_zero]
        exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
      rw [h₁,mul_one]
      nlinarith [sq_nonneg (s^2/2 * f x - 1)]
  rw [mul_av,av_add,mul_av] at he
  refine he.trans (add_le_add_left ?_ _)
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

lemma paid (hs : 0 < s) (h : Relay.Match P Q (1/s^2) ω)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hg : ∀ x, g x = 0 ∨ g x = 1)
    (he : ∀ u v, P u = Q v → f u = 0 → g v = 1) :
    s^2/2 ≤ av (fun x => f x + g x) := by
  let R (d : Y) := Wire.mark (∃ u, P u = d ∧ f u = 0)
  have h₁ : av (ω false) ≤ av (fun x => ω false x * f x) +
      av (fun x => ω false x * R (P x)) := by
    rw [← av_add]
    refine av_mono fun x => ?_
    rcases hf x with hx|hx
    · rw [hx,mul_zero,zero_add,show R (P x) = 1 from mark_true ⟨x,rfl,hx⟩,mul_one]
    rw [hx,mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (h.pos _ _) (mark_nn _))
  rw [h.mass,h.move R] at h₁
  have h₂ := av_mono (f:=fun x => ω true x * R (Q x))
      (g:=fun x => ω true x * g x) fun x => by
    apply mul_le_mul_of_nonneg_left _ (h.pos _ _)
    unfold R Wire.mark
    split
    · next ha =>
        obtain ⟨u,hu,hf'⟩ := ha
        exact (he u x hu hf').symm.le
    rcases hg x with hx|hx <;> simp [hx]
  rw [av_add]
  have h₃ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add_right h₂ _)) (sq_nonneg s)
  linarith only [h₃,fee hs (h.cost false) hf,fee hs (h.cost true) hg]

end Bulk.Spur
