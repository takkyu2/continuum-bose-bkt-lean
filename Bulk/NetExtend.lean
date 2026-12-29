module

public import Bulk.NetCharge
public import Bulk.NetGreedy

/-! # Extending the bound on the expected maximum across a gap of scales -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


variable {K N d D F : ℕ} {e e' ε η : ℝ}

def Enough (G : Network ι V b m) (j : ℕ) (x : Point) (F : ℕ) (e : ℝ) :=
  ∃ P : Finset ι, P.card ≤ F ∧ potential G j x ≤ value G P j x + e * cap b m j

lemma smaller {n n' : ℕ} (hb : Wide b a) (h : n' ≤ n) (hs : Scale b m a n k ε) :
    Scale b m a n' k ε :=
  le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h)
    (mul_nonneg (by norm_num) hb.fee_pos.le)) hs

lemma initial (G : Network ι V b m) (hb : Budget b m a p q K) (x : Point)
    (hn : K * 2^j ≤ F) (he : 0 ≤ e) (hε : 0 ≤ ε)
    (hs : Scale b m a (K * 2^j) 0 ε) (hq : p + 2*q + sliceError j ε ≤ 1/4) :
    Enough G j x F e := by
  obtain ⟨B,hB,h⟩ := hb.reserve G j x
  exact ⟨B,hB.trans hn,(base_value (h B (Finset.Subset.refl _)) hb hε
    (smaller hb.wide hB hs) hq).trans (le_add_of_nonneg_right
      (mul_nonneg he (G.cap hb.bpos j).le))⟩

theorem extend (G : Network ι V b m) (hb : Budget b m a p q K) (x : Point)
    (hk : k ≤ j) (hd : d ≤ k) (hN : 0 < N) (hη : 1 ≤ N * η)
    (hn : K * 2^j + (N+1) * D ≤ F) (he : 0 ≤ e') (hε : 0 ≤ ε)
    (hs : Scale b m a F k ε) (hq : e + charge b m j d k ε η q ≤ e')
    (hprev : ∀ y, Enough G k y D e) :
    Enough G j x F e' := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm] at hl
  subst j
  obtain ⟨B,hB,h⟩ := hb.reserve G (l+k) x
  obtain ⟨P,hp,hc,ht⟩ := greedy G B (l+k) x hN hη D
  rw [Nat.succ_mul,← add_assoc] at hn
  have hu := hc.trans (Nat.add_le_add_right hB (N*D))
  refine ⟨P,by omega,piece_total G P fun y hy => ?_⟩
  have hp' := G.cap hb.bpos k
  by_cases hh : (sites G (l+k) x ∩ descend b k y).Nonempty
  · obtain ⟨T,hT,hv⟩ := hprev y
    have hm := (Finset.card_union_le P T).trans ((add_le_add hu hT).trans hn)
    have h1 := linked hy hh
    have h2 := charge_bound hb (fun _ hh => h _ (hp.trans hh)) hε hd
      (smaller hb.wide hm hs) (ht T hT) hy h1.2
    rw [h1.1]
    linarith only [h2,hv,mul_le_mul_of_nonneg_right hq hp'.le]
  · rw [piece,Finset.not_nonempty_iff_eq_empty.mp hh,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact add_nonneg (quota_nn _ _ _ _ _ _) (mul_nonneg he hp'.le)

end Bulk.Net
