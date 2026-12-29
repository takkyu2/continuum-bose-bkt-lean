module

public import Bulk.FlockExchange
public import Bulk.PillarQuorum
public import Bulk.FlockFloor

/-! # Spreading all selected cycles on the large subset -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Net Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T B : Finset ι} {x y : Point} {j k l K F : ℕ}
    {S A C : Finset Point} {p q a w : ℝ} {φ : V → ℝ} {ε : ℝ}

variable (r : ℕ) [NeZero r]

lemma spread (hg : Guard b m K j l F a p q w) (hc : Hub G j l C w)
    (hx : x ∈ C) (hy : y ∈ C) (hp : P.card ≤ F)
    (hr : reserveAll G j C p P) (hy' : rich G j y)
    (hq : q ≤ seed r / 65536)
    (hL : seed r * cap b m j / 2 ≤ merit r G P j x) :
    seed r * cap b m j / 1024 ≤ visiting r G P j x y := by
  let L := cap b m j
  let H := fun π => prize r G π (pool G (active π P) j x)
  let Z := fun π => (pool G (active π P) j y).card
  let M := fun π => miss G j y (sites G j y) (active π P)
  have h0 : 0 < L := G.cap hg.budget.bpos j
  have h1 (π : Perm ι) : 7/8 * L * H π ≤ 64 * ((Z π:ℝ) * H π) +
      32 * m * M π * L := by
    have hh : H π ≤ L := (prize_le r _ _ _).trans (pool_card G _ _ _)
    have h2 : 7/8 * L ≤ 64 * (Z π:ℝ) + 32 * m * M π := hy'.mass _
    have hn : 0 ≤ M π := miss_nn _ _ _ _ _
    linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ H π from prize_nn r _ _ _),
      mul_le_mul_of_nonneg_left hh (show 0 ≤ 32 * m * M π by positivity)]
  have h2 := G.unit.mono h1
  rw [avg_left,avg_add,avg_left,avg_right,avg_left] at h2
  have h3 : avg G.weight (fun π => (Z π:ℝ) * H π) ≤
      L * visiting r G P j x y + 6*q*L^2 := exchange r hg hc hx hy hp hr
  have h4 : 32 * m * avg G.weight M ≤ L * (2*q) := by
    refine (mul_le_mul_of_nonneg_left ((hr _ hy).expect_miss hg.budget (Finset.Subset.refl _))
      (by positivity : (0:ℝ) ≤ 32*m)).trans ?_
    unfold L cap
    rw [mul_assoc (32*(m:ℝ))]
    have := hg.budget.qpos
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sites_le _ _ _) (by positivity))
      (by positivity)
  change seed r * L / 2 ≤ avg G.weight H at hL
  apply (mul_le_mul_iff_right₀ h0).mp
  change L * (seed r * L / 1024) ≤ _
  linarith only [h2,h3,mul_le_mul_of_nonneg_right h4 h0.le,
    mul_le_mul_of_nonneg_left hL h0.le,
    mul_le_mul_of_nonneg_right hq (sq_nonneg L),mul_nonneg (seed_pos r).le (sq_nonneg L)]


lemma collect (G : Network ι V b m) (P : Finset ι) (j l : ℕ) (x : Point)
    (ha : A ⊆ descend b l 0) :
    ∑ y ∈ A, visiting r G P j x y ≤ avg G.weight (fun π => prize r G π Finset.univ) := by
  unfold visiting
  rw [← avg_sum G.weight A (fun y π => score π (pool G (active π P) j y) (delegation r G P j x π))]
  refine G.unit.mono fun π => ?_
  let R := active π P
  let I := delegation r G P j x π
  let k := least π Finset.univ I
  have hn := fun z => (ballot_mem π I k z).1
  have h1 : ∑ i ∈ R, ballot π I k i ≤ score π Finset.univ I :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hn i
  refine le_trans ?_ ((debit_bound G R hn (descend b (l+j) 0)).trans
    (h1.trans (prize_ge G π Finset.univ I)))
  rw [sum_split]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg ha
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => debit_nn G R hn _))
  refine Finset.sum_le_sum fun y _ => (score_le π (pool G R j y) I k).trans ?_
  unfold seats pool
  rw [← debit_sum (fun _ h => kept_primary h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (leaves_in _ _ _ _)
    fun _ _ _ => debit_nn G R hn _

end Bulk.Flock
