module

public import Bulk.FlockCompare
public import Bulk.FlockSite

/-! # Every rank has uniformly positive expected occupancy in an intact box -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Net Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T B : Finset ι} {x y : Point} {j k l K F : ℕ}
    {S A C : Finset Point} {p q a w : ℝ} {φ : V → ℝ} {ε : ℝ}

variable (r : ℕ) [NeZero r]

def seed (r : ℕ) := odds r / (128*r)

lemma seed_pos : 0 < seed r := by
  have hr := NeZero.pos r
  unfold seed;have := odds_pos r;positivity

lemma seed_bound : seed r ≤ 1 := by
  have hr : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from NeZero.pos r)
  rw [seed,div_le_iff₀ (by linarith)]
  linarith [odds_le r]

lemma local_start (G : Network ι V b m) (h : r ≤ m) (hy : G.primary 0 y) :
    (32*m:ℝ) * (2 * seed r) ≤
    avg G.weight (fun π => prize r G π (Finset.univ.image (G.label y))) := by
  have hr := NeZero.pos r
  refine le_trans ?_ (stock G hy h (Nat.mul_div_le m r))
  have h0 : r ≤ r * (m/r) := Nat.le_mul_of_pos_right _ (Nat.div_pos h hr)
  have h1 : (m:ℝ) ≤ 2 * r * ((m/r:ℕ):ℝ) := by
    exact_mod_cast (show m ≤ 2 * r * (m/r) by
      rw [mul_assoc]
      have := Nat.mod_add_div m r
      have := Nat.mod_lt m hr
      omega)
  rw [seed]
  have h2 := mul_le_mul_of_nonneg_right h1 (odds_pos r).le
  field_simp
  linarith

lemma scratch (G : Network ι V b m) (R : Finset ι) (hy : G.primary 0 y)
    (π : Perm ι) (x : Point) (j : ℕ) :
    prize r G π (Finset.univ.image (G.label y)) ≤ prize r G π (pane G R j x 0 y) +
      ∑ l, (mark (y ∉ retained G R j x) + mark (G.label y l ∉ R)) := by
  refine prize_diff r G π _ _ (Finset.sum_nonneg fun _ _ => add_nonneg (mark_nn _) (mark_nn _)) ?_
  intro i
  have hinj : Function.Injective (G.label y) := fun _ _ hh => (G.inj _ hy _ hy _ _ hh).2
  rw [local_count,count,Finset.sum_image hinj.injOn,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  have hl := hit_mem π i (G.label y l)
  by_cases a : y ∈ retained G R j x <;> by_cases c : G.label y l ∈ R <;>
    simp [a,c] <;> linarith [hl.1,hl.2]

lemma local_floor (h : Rare G (sites G j x) p P) (hb : Budget b m a p q K)
    (hr : r ≤ m) (hz : y ∈ sites G j x) :
    (32*m:ℝ) * (2*seed r - 2*q - p) ≤
      avg G.weight (fun π => prize r G π (pane G (active π P) j x 0 y)) := by
  have hy := site_primary hz
  have hu := (local_start r G hr hy).trans
    (G.unit.mono fun π => scratch r G (active π P) hy π x j)
  rw [avg_add,avg_sum G.weight Finset.univ (fun l π => mark (y ∉ retained G (active π P) j x) +
    mark (G.label y l ∉ active π P))] at hu
  have h1 := hu.trans (add_le_add le_rfl
    (Finset.sum_le_sum fun l _ => (avg_add G.weight _ _).trans_le
      (add_le_add (h.lost hb hz) (h.single hz hy l))))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,slot_card] at h1
  push_cast at h1
  linarith

end Bulk.Flock
