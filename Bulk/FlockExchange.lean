module

public import Bulk.FlockCompare
public import Bulk.PillarExchange

/-! # Comparing the poorest member at the target with the list at the source -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Net Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T B : Finset ι} {x y : Point} {j k l K F : ℕ}
    {S A C : Finset Point} {p q a w : ℝ} {φ : V → ℝ} {ε : ℝ}

variable (r : ℕ) [NeZero r]

lemma list_bind (hg : Guard b m K j l F a p q w) (hc : Hub G j l C w)
    (hx : x ∈ C) (hy : y ∈ C) (hp : P.card ≤ F)
    (hm : 0 < mass G.weight P R) (I : Perm ι → Fin r → ι) (t : Perm ι → Fin r) :
    avg (slice G.weight P R) (fun π =>
      (pool G R j y).card * seats π (pool G R j x) (I π) (t π) -
        cap b m j * seats π (pool G R j y) (I π) (t π)) ≤
      (5*q + outage G j C R) * (cap b m j)^2 := by
  have hb := hg.budget
  have hl := G.cap hb.bpos j
  have hs := slice_unit G.unit.nn hm
  have h1 := pool_card G R j x
  have h2 := pool_card G R j y
  have h3 (z : Point) : 0 ≤ avg (slice G.weight P R)
      (fun π => seats π (pool G R j z) (I π) (t π)) := hs.nonneg fun _ => seats_nn _ _ _ _
  rw [avg_sub,avg_left,avg_left,sub_le_iff_le_add']
  by_cases he : ∃ z ∈ C, ¬tree G R j z
  · rw [outage,mark_true he]
    have h4 := hs.bound (r := cap b m j)
      (fun π => (seats_le π (pool G R j x) (I π) (t π)).trans h1)
    refine le_trans (mul_le_mul h2 h4 (h3 x) hl.le) ?_
    linarith [mul_nonneg hl.le (h3 y),mul_nonneg hb.qpos.le (sq_nonneg (cap b m j))]
  push Not at he
  obtain ⟨φ,hv,hd⟩ := G.uniform.cycle_energy G.unit.nn hm (ballot_test I t) G.fixed
  have hn : (P.card:ℝ) ≤ F := by exact_mod_cast hp
  have hfit : Scale b m a P.card j q := le_trans
    (mul_le_mul_of_nonneg_left hn (by unfold fee;have := hb.wide.pos;positivity)) hg.fit
  have h4 (z : Point) := pane_mean hb.wide hb.qpos.le hfit hv hd j z z
  simp only [full_pane,conditional_sum] at h4
  have h5 := hg.field_sq hc hx hy he (show variation G.tail G.ref R φ ≤ 72 * F by
    linarith [Nat.cast_nonneg F (α := ℝ)])
  refine le_trans (transfer_scalar (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (h3 x) (h3 y) hb.qpos.le h1 h2 (h4 x) (h4 y) h5) (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mark_nn _)) (sq_nonneg _)

lemma list_exchange (hg : Guard b m K j l F a p q w) (hc : Hub G j l C w)
    (hx : x ∈ C) (hy : y ∈ C) (hp : P.card ≤ F)
    (hr : reserveAll G j C p P) (I : Perm ι → Fin r → ι) (t : Perm ι → Fin r) :
    avg G.weight (fun π =>
      (pool G (active π P) j y).card * seats π (pool G (active π P) j x) (I π) (t π)) ≤
    cap b m j * avg G.weight (fun π => seats π (pool G (active π P) j y) (I π) (t π)) +
      6*q * (cap b m j)^2 := by
  have h := slice_compare G.unit P (fun R π =>
      (pool G R j y).card * seats π (pool G R j x) (I π) (t π) -
        cap b m j * seats π (pool G R j y) (I π) (t π))
    _ (fun _ hm => list_bind r hg hc hx hy hp hm I t)
  rw [avg_sub,avg_left,avg_right,avg_add,G.unit.const,sub_le_iff_le_add'] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by linarith only [hg.reliable hc hr]) (sq_nonneg _)))


def delegation (G : Network ι V b m) (P : Finset ι) (j : ℕ) (x : Point) (π : Perm ι) :=
  best r G π (pool G (active π P) j x)

def visiting (G : Network ι V b m) (P : Finset ι) (j : ℕ) (x y : Point) :=
  avg G.weight fun π => score π (pool G (active π P) j y) (delegation r G P j x π)


lemma exchange (hg : Guard b m K j l F a p q w) (hc : Hub G j l C w)
    (hx : x ∈ C) (hy : y ∈ C) (hp : P.card ≤ F)
    (hr : reserveAll G j C p P) :
    avg G.weight (fun π =>
      (pool G (active π P) j y).card * prize r G π (pool G (active π P) j x)) ≤
    cap b m j * visiting r G P j x y + 6*q * (cap b m j)^2 := by
  let I := delegation r G P j x
  let t := fun π => least π (pool G (active π P) j y) (I π)
  refine le_trans (G.unit.mono fun π =>
    mul_le_mul_of_nonneg_left (score_le π (pool G (active π P) j x) (I π) (t π))
      (Nat.cast_nonneg (pool G (active π P) j y).card)) ?_
  exact list_exchange r hg hc hx hy hp hr I t

end Bulk.Flock
