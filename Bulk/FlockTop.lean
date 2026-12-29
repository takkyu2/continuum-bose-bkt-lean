module

public import Bulk.FlockSpread
public import Bulk.FlockPlan

/-! # A macroscopic lower bound for the r-th cycle in a damaged network -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Net Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T B : Finset ι} {x y : Point} {j k l K F : ℕ}
    {S A C : Finset Point} {p q a w : ℝ} {φ : V → ℝ} {ε : ℝ}

variable (r : ℕ) [NeZero r]
variable {J : ℕ}

lemma spawn (hx : rich G j x) (hb : 1 ≤ b)
    (hr : reserve J j ≤ seed r/8)
    (he : Ready r G j x (pinsAt K j) (reserve J j))
    (hB : B.card = K * 2^j) :
    ∃ P : Finset ι, B ⊆ P ∧ P.card ≤ 2 * pinsAt K j ∧ seed r * cap b m j / 2 ≤ merit r G P j x := by
  obtain ⟨T,hT,h⟩ := he
  refine ⟨B ∪ T,Finset.subset_union_left,?_,?_⟩
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (hB.trans_le (pins_min _ _)) hT)
  have h1 : merit r G T j x ≤ merit r G (B ∪ T) j x :=
    G.unit.mono fun π => prize_mono r G π (pool_mono G (active_mono π Finset.subset_union_right) _ _)
  have h2 := mul_le_mul_of_nonneg_right hr (G.cap hb j).le
  unfold rich at hx
  unfold hope at h
  unfold cap at h h2 ⊢
  linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ _) (seed_pos r).le),
    h,h1,h2,show 0 ≤ (m:ℝ) * vol b j * seed r from
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (size_pos hb _).le) (seed_pos r).le]

theorem quorum_rank (hg : Guard b m K j l (2 * pinsAt K j) a p q w)
    (hc : Hub G j l C w) (hd : 64 * drain b G.primary l j ≤ vol b (l+j))
    (hs : reserve J j ≤ seed r/8) (hq : q ≤ seed r/65536)
    (he : ∀ x, Ready r G j x (pinsAt K j) (reserve J j)) :
    seed r * cap b m (l+j) / 2048 ≤ avg G.weight (fun π => prize r G π Finset.univ) := by
  have hb := hg.budget.bpos
  obtain ⟨A,ha,hr,hsize⟩ := quorum hb hc hd
  have hA : (0:ℝ) < A.card := by linarith [size_pos hb l]
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hA)
  obtain ⟨B,hB,h⟩ := hg.reserve hc (ha hx)
  obtain ⟨P,hb',hp,hL⟩ := spawn r (hr x hx) hb hs (he x) hB
  have h1 := Finset.sum_le_sum (fun y hy =>
    spread r hg hc (ha hx) (ha hy) hp (h P hb') (hr y hy) hq hL)
  rw [Finset.sum_const,nsmul_eq_mul] at h1
  refine le_trans ?_ (h1.trans (collect r G P j l x (ha.trans hc.1)))
  rw [cap_add]
  linarith only [mul_le_mul_of_nonneg_right hsize (mul_nonneg (G.cap hb j).le (seed_pos r).le)]

end Bulk.Flock
