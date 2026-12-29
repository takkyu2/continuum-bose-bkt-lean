module

public import Bulk.PillarQuorum

/-! # A macroscopic cycle despite many missing boxes at the comparison scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net

open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T B : Finset ι} {x y : Point} {j k l K F r : ℕ}
    {S A C : Finset Point} {p q a w : ℝ} {φ : V → ℝ}

lemma rich.seed (hx : rich G j x) (hb : 1 ≤ b)
    (he : Enough G j x (pinsAt K j) (allowance j))
    (hB : B.card = K * 2^j) :
    ∃ P : Finset ι, B ⊆ P ∧ P.card ≤ 2 * pinsAt K j ∧ cap b m j / 8 ≤ value G P j x := by
  obtain ⟨T,hT,h⟩ := he
  refine ⟨B ∪ T,Finset.subset_union_left,?_,?_⟩
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (hB.trans_le (pins_min _ _)) hT)
  have h1 : value G T j x ≤ value G (B ∪ T) j x :=
    G.unit.mono fun π => peak_mono G π (pool_mono G (active_mono π Finset.subset_union_right) _ _)
  have h2 := mul_le_mul_of_nonneg_right (allowance_le j) (G.cap hb j).le
  unfold rich at hx
  unfold potential at h
  unfold cap at h h2 ⊢
  linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg m : (0:ℝ) ≤ _),
    h,h1,h2,show 0 ≤ (m:ℝ) * vol b j from mul_nonneg (Nat.cast_nonneg _) (size_pos hb _).le]

theorem Guard.peak (hg : Guard b m K j l (2 * pinsAt K j) a p q w)
    (hc : Hub G j l C w) (hd : 64 * drain b G.primary l j ≤ vol b (l+j))
    (he : ∀ x, Enough G j x (pinsAt K j) (allowance j)) :
    cap b m (l+j) / 2048 ≤ avg G.weight (fun π => Net.peak G π Finset.univ) := by
  have hb := hg.budget.bpos
  obtain ⟨A,ha,hr,hsize⟩ := quorum hb hc hd
  have hA : (0:ℝ) < A.card := by linarith [size_pos hb l]
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hA)
  obtain ⟨B,hB,h⟩ := hg.reserve hc (ha hx)
  obtain ⟨P,hb',hp,hL⟩ := (hr x hx).seed hb (he x) hB
  have h1 := Finset.sum_le_sum (fun y hy =>
    hg.spread hc (ha hx) (ha hy) hp (h P hb') (hr y hy) hL)
  rw [Finset.sum_const,nsmul_eq_mul] at h1
  refine le_trans ?_ (h1.trans (across G P j l x (ha.trans hc.1)))
  rw [cap_add]
  linarith only [mul_le_mul_of_nonneg_right hsize (G.cap hb j).le]

end Bulk.Net
