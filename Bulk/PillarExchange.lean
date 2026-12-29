module

public import Bulk.PillarReserve

/-! # Transferring the occupancy of one selected cycle between distant boxes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net

open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T B : Finset ι} {x y : Point} {j k l K F r : ℕ}
    {S A C : Finset Point} {p q a w : ℝ} {φ : V → ℝ}

lemma transfer_scalar {X Y x y L u v ε : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (_hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ ε) (hu' : u ≤ L) (hv' : v ≤ L)
    (hX : |x-u*X| ≤ 2*ε*L) (hY : |y-v*Y| ≤ 2*ε*L) (h : (X-Y)^2 ≤ ε^2) :
    v * x ≤ L * y + 5*ε*L^2 := by
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hX).2 hv
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hY).1 hu
  have h3 := mul_le_mul_of_nonneg_left (le_of_sq_le_sq h he) (mul_nonneg hu hv)
  have hL := hu.trans hu'
  have h4 := mul_le_mul_of_nonneg_right hu' (mul_nonneg he hL)
  have h5 := mul_le_mul_of_nonneg_right hv' (mul_nonneg he hL)
  have h6 := mul_le_mul_of_nonneg_left (mul_le_mul hu' hv' hv hL) he
  linarith only [h1,h2,h3,h4,h5,h6,mul_le_mul_of_nonneg_right hu' hy]

lemma Guard.bind (hg : Guard b m K j l F a p q w) (hc : Hub G j l C w)
    (hx : x ∈ C) (hy : y ∈ C) (hp : P.card ≤ F)
    (hm : 0 < mass G.weight P R) (t : Perm ι → ι) :
    avg (slice G.weight P R) (fun π =>
      (pool G R j y).card * count π (pool G R j x) (t π) -
        cap b m j * count π (pool G R j y) (t π)) ≤
      (5*q + outage G j C R) * (cap b m j)^2 := by
  have hb := hg.budget
  have hl := G.cap hb.bpos j
  have hs := slice_unit G.unit.nn hm
  have h1 := pool_card G R j x
  have h2 := pool_card G R j y
  have h3 (z : Point) : 0 ≤ avg (slice G.weight P R)
      (fun π => count π (pool G R j z) (t π)) := hs.nonneg fun _ => count_nn _ _ _
  rw [avg_sub,avg_left,avg_left,sub_le_iff_le_add']
  by_cases he : ∃ z ∈ C, ¬tree G R j z
  · rw [outage,mark_true he]
    have h4 := hs.bound (r := cap b m j)
      (fun π => (count_le π (pool G R j x) (t π)).trans h1)
    refine le_trans (mul_le_mul h2 h4 (h3 x) hl.le) ?_
    linarith [mul_nonneg hl.le (h3 y),mul_nonneg hb.qpos.le (sq_nonneg (cap b m j))]
  push Not at he
  obtain ⟨φ,hv,hd⟩ := G.uniform.cycle_energy G.unit.nn hm (hit_test t) G.fixed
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

lemma Guard.exchange (hg : Guard b m K j l F a p q w) (hc : Hub G j l C w)
    (hx : x ∈ C) (hy : y ∈ C) (hp : P.card ≤ F)
    (hr : reserveAll G j C p P) (t : Perm ι → ι) :
    avg G.weight (fun π =>
      (pool G (active π P) j y).card * count π (pool G (active π P) j x) (t π)) ≤
    cap b m j * avg G.weight (fun π => count π (pool G (active π P) j y) (t π)) +
      6*q * (cap b m j)^2 := by
  have h := slice_compare G.unit P (fun R π =>
      (pool G R j y).card * count π (pool G R j x) (t π) -
        cap b m j * count π (pool G R j y) (t π))
    _ (fun _ hm => hg.bind hc hx hy hp hm t)
  rw [avg_sub,avg_left,avg_right,avg_add,G.unit.const,sub_le_iff_le_add'] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by linarith only [hg.reliable hc hr]) (sq_nonneg _)))

end Bulk.Net
