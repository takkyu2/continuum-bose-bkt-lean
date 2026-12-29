module

public import Bulk.RailMinimum
public import Bulk.RailStore

/-! # Paying the lattice lower bound after conditioning on the endpoints -/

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


lemma Pick.budget (h : Pick D π c κ) (obs : Bulk.Test M) (A : Reading D obs.z)
    (hj : ∀ x y : Vertex k, obs.jump x y = 0) (t : ℝ) {a : ι → Bool}
    (hu : mass D r π c a ≠ 0) :
    (Fintype.card (Coins k M):ℝ≥0∞) * ENNReal.ofReal (obs.budget m) ≤
      ∑ u, average D π c (write κ a u) (test A t obs.pay) := by
  choose g hg using (fun d => obs.minimum (group m M d)
    (fun u => Phase.flux obs.z (current m u)))
  have he := obs.valid m g
  simp only [Phase.lineSum,hj,zero_mul,sum_const_zero,add_zero] at he
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => obs.nonneg _),sum_by_sector m,sum_by_sector m
    (fun u => average D π c (write κ a u) (test A t obs.pay))]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨u,_,hu'⟩ := mem_image.mp hd
  refine le_trans ?_ (h.loss A hu obs.pay obs.nonneg t d ⟨u,hu'⟩ (g d) (hg d))
  exact le_of_eq (sum_congr rfl fun w hv => by rw [show divergence (current m w) = d from (mem_filter.mp hv).2])

lemma Pick.weighted (h : Pick D π c κ) (obs : Bulk.Test M) (A : Reading D obs.z)
    (hj : ∀ x y : Vertex k, obs.jump x y = 0) (t : ℝ) (r : ℝ) :
    (∑ a, mass D r π c a) * ENNReal.ofReal (obs.budget m) ≤
      ∑ a, mass D r π c a * average D π c a (test A t obs.pay) := by
  rw [← ENNReal.mul_le_mul_iff_right card_coins_ne_zero
    (ENNReal.natCast_ne_top (Fintype.card (Coins k M)))]
  have he := h.swap_sum (r:=r) (fun a => average D π c a (test A t obs.pay))
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at he
  rw [← he,sum_mul,mul_sum]
  refine sum_le_sum fun a _ => ?_
  by_cases hz : mass D r π c a = 0
  · simp [hz]
  rw [mul_left_comm]
  exact mul_le_mul_right (h.budget obs A hj t hz) _

end Bulk.Rail
