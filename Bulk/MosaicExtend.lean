module

public import Bulk.MosaicInitial

/-! # Move all local choices to one common set of pins -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net
open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m j k K l J d : ℕ}
    {G : Network ι V b m} {P R T : Finset ι} {x y z : Point} {a p q ε η : ℝ}

namespace Panel

variable (U : Panel ι)

variable {N F D : ℕ} {e e' : ℝ}

theorem extend (G : Network ι V b m) (hb : Budget b m a p q K) (x : Point)
    (hk : k ≤ j) (hd : d ≤ k) (hN : 0 < N) (hη : 1 ≤ N * η)
    (hn : K * 2^j + (N+1) * D ≤ F) (he : 0 ≤ e') (hε : 0 ≤ ε)
    (hs : Scale b m a F k ε) (hq : e + charge b m j d k ε η q ≤ e')
    (hprev : ∀ y, U.Proved G k y D e) :
    U.Proved G j x F e' := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm] at hl
  subst j
  obtain ⟨B,hB,h⟩ := hb.reserve G (l+k) x
  obtain ⟨P,hp,hc,ht⟩ := greedy G B (l+k) x hN hη D
  rw [Nat.succ_mul,← add_assoc] at hn
  have hu := hc.trans (Nat.add_le_add_right hB (N*D))
  refine ⟨P,by omega,U.total_le G P fun y hy => ?_⟩
  have hp' := G.cap hb.bpos k
  by_cases hh : (sites G (l+k) x ∩ descend b k y).Nonempty
  · obtain ⟨T,hT,hv⟩ := hprev y
    have hm := (Finset.card_union_le P T).trans ((add_le_add hu hT).trans hn)
    have h1 := linked hy hh
    have h2 := U.charge_bound hb (fun _ hh => h _ (hp.trans hh)) hε hd
      (smaller hb.wide hm hs) (ht T hT) hy h1.2
    rw [show sites G (l+k) x ∩ descend b k y = sites G k y from branch_eq hy hh]
    change U.total G k y ≤ _
    linarith only [h2,hv,mul_le_mul_of_nonneg_right hq hp'.le]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty]
    exact add_nonneg (U.quota_nn _ _ _ _ _ _) (mul_nonneg he hp'.le)


end Panel
end Bulk.Net
