module

public import Bulk.CoveLinear

/-! # The finite sum of returns after peeling off an even number of links -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

open Surf

def strip (v : Space → ℝ≥0∞) (L T : ℝ) (n k : ℕ) (x y : Space) :=
  ∑ i ∈ range k, hop L (((i+1:ℕ):ℝ)*(1/T)) x y * Z v L T (n+k-i)

def sweep (v : Space → ℝ≥0∞) (L T : ℝ) (n k : ℕ) (x y : Space) :=
  ∑ i ∈ range k, hop L (((i+3:ℕ):ℝ)*(1/T)) x y * Z v L T (n+k-i)

lemma strip_step (v : Space → ℝ≥0∞) (L T : ℝ) (n k : ℕ) (p q : Space) :
    strip v L T n (k+2) p q =
      hop L (1/T) p q * Z v L T (n+k+2) + hop L (1/T+1/T) p q * Z v L T (n+k+1) +
        sweep v L T n k p q := by
  rw [strip,sum_range_succ',sum_range_succ']
  simp only [Nat.add_sub_add_right,Nat.sub_zero,Nat.cast_zero,Nat.cast_one,zero_add,one_mul,
    ← Nat.add_assoc, Nat.succ_sub_succ_eq_sub]
  rw [show ((2:ℕ):ℝ)*(1/T) = 1/T+1/T by push_cast; ring,sweep]
  simp only [show ∀ i : ℕ, i + 1 + 1 + 1 = i + 3 from fun _ => rfl]
  ac_rfl

lemma strip_send (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (n k : ℕ) (p q : Space) :
    send hv hL (one_div_pos.mpr hT) p (fun u => strip v L T n k u q) ≤
      sweep v L T n k p q := by
  let F (i : ℕ) (u : Space) :=
    hop L (((i+1:ℕ):ℝ)*(1/T)) u q * Z v L T (n+k-i)
  have hf (i : ℕ) : Measurable (F i) := by unfold F;fun_prop
  rw [show (fun u => strip v L T n k u q) = (fun u => ∑ i ∈ range k, F i u) from rfl,
    send_sum _ _ _ _ F hf k,sweep]
  refine sum_le_sum fun i _ => ?_
  unfold F
  rw [send_mul _ _ _ _ (f := fun u => hop L (((i+1:ℕ):ℝ)*(1/T)) u q) (by fun_prop),
    show ((i+3:ℕ):ℝ)*(1/T) = 1/T+1/T+((i+1:ℕ):ℝ)*(1/T) by push_cast;ring]
  exact mul_le_mul_left (couple_hop hv hL _ (by positivity) _ _) _

end Bulk.Cove
