module

public import Bulk.SpurFee

/-! # Comparing pairs of closed fibers via a cut in opposite directions -/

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


def gain (M : ℕ) (s : ℝ) (x y : Vertex k) (m : Mask k) :=
  if s ≤ currentAffinity M m x y then s^2/2 else 0

lemma gain_nn : 0 ≤ gain M s x y m := by unfold gain;split <;> positivity

def prize (D : Board ι k) (π : Perm ι) (c : ι → Paint) (x y : Vertex k) (a : ι → Bool) :=
  ENNReal.ofReal (wins D π c a x y) + ENNReal.ofReal (wins D π c a y x)

lemma win_nn : 0 ≤ wins D π c a x y := mark_nn _

lemma rival (h : Pick D π c κ) (hne : x ≠ y)
    (he : divergence (current m u) + (Relay.pin x - Relay.pin y) = divergence (current m v))
    (hf : wins D π c (write κ a u) y x = 0) : wins D π c (write κ a v) x y = 1 := by
  rw [Relay.pin,Relay.pin,← add_sub_assoc] at he
  have h₁ := shift (a:=a) h hne he.symm
  have h₂ := shift (a:=a) (u:=v) (v:=u) h hne.symm (by rw [← he];abel)
  have h₃ : (opened D π c (write κ a u) y x).card < (fiber D π c (write κ a u)).card := by
    by_contra! ht
    rw [wins,mark_true ht] at hf
    exact one_ne_zero hf
  exact mark_true (h₂.trans (h₃.le.trans h₁))

lemma compare (h : Pick D π c κ) (hne : x ≠ y) (hs : 0 < s) (a : ι → Bool) :
    (Fintype.card (Coins k M):ℝ≥0∞) * ENNReal.ofReal (gain M s x y m) ≤
      ∑ u, prize D π c x y (write κ a u) := by
  rw [gain]
  split
  · next ha =>
      rw [Relay.cubic_overlap] at ha
      obtain ⟨ω,hω⟩ := Relay.overlap_match _ _ hs ha
      have hb := paid (f:=fun u => wins D π c (write κ a u) y x)
        (g:=fun v => wins D π c (write κ a v) x y) hs hω (fun _ => win_eq) (fun _ => win_eq)
        (fun _ _ => rival h hne)
      rw [Relay.av,le_div_iff₀ (by positivity),mul_comm] at hb
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      refine (ENNReal.ofReal_le_ofReal hb).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => add_nonneg win_nn win_nn)]
      exact sum_congr rfl fun _ _ => by rw [prize,ENNReal.ofReal_add win_nn win_nn,add_comm]
  simp

lemma weighted (h : Pick D π c κ) (hne : x ≠ y) (hs : 0 < s) (r : ℝ) :
    (∑ a, mass D r π c a) * ENNReal.ofReal (gain M s x y m) ≤
      ∑ a, mass D r π c a * prize D π c x y a := by
  rw [← ENNReal.mul_le_mul_iff_right card_coins_ne_zero
    (ENNReal.natCast_ne_top (Fintype.card (Coins k M)))]
  have he := h.swap_sum (r:=r) (prize D π c x y)
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at he
  rw [← he,sum_mul,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (compare h hne hs a) _

end Bulk.Spur
