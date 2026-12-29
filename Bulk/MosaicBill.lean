module

public import Bulk.MosaicQuota

/-! # Choosing the optimal cycle test separately at every source -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net
open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m j k K l J d : ℕ}
    {G : Network ι V b m} {P R T : Finset ι} {x y z : Point} {a p q ε η : ℝ}

namespace Panel

variable (U : Panel ι)

def localPay (G : Network ι V b m) (z : Point) (π : Perm ι) (A : Finset ι) :=
  ∑ l, U.pay π A (G.label z l)

lemma local_pick (G : Network ι V b m) (z : Point) (π : Perm ι) :
    ∃ A, ∀ B, U.localPay G z π B ≤ U.localPay G z π A := by
  obtain ⟨A,_,h⟩ := Finset.exists_max_image Finset.univ (U.localPay G z π) Finset.univ_nonempty
  exact ⟨A,fun B => h B (Finset.mem_univ _)⟩

def bill (G : Network ι V b m) (z : Point) :=
  avg G.weight fun π => U.localPay G z π (U.local_pick G z π).choose

lemma bill_nn (G : Network ι V b m) (z : Point) : 0 ≤ U.bill G z :=
  G.unit.nonneg fun _ => Finset.sum_nonneg fun _ _ => U.nn _ _ _

lemma bill_dominates (G : Network ι V b m) (z : Point) (A : Perm ι → Finset ι) :
    avg G.weight (fun π => U.localPay G z π (A π)) ≤ U.bill G z :=
  G.unit.mono fun π => (U.local_pick G z π).choose_spec _

lemma partial_pay (G : Network ι V b m) (R : Finset ι) (j : ℕ) (x z : Point)
    (π : Perm ι) (A : Finset ι) :
    (∑ l, mark (z ∈ retained G R j x) * mark (G.label z l ∈ R) * U.pay π A (G.label z l)) ≤
      U.score π (pane G R j x 0 z) := by
  refine le_trans ?_ (U.ge π _ A)
  rw [← pane_debit,descend_zero,Finset.sum_singleton]
  by_cases hz : z ∈ retained G R j x
  · rw [ite_eq_left hz,debit,ite_eq_left (kept_primary hz)]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases h : G.label z l ∈ R <;> simp [h,hz]
  · simp [hz]

lemma local_bill (h : Rare G (sites G j x) p P) (hb : Budget b m a p q K)
    (hz : z ∈ sites G j x) :
    U.bill G z ≤ avg G.weight (fun π => U.score π (pane G (active π P) j x 0 z)) +
      (2*q+p)*(32*m) := by
  let A := fun π => (U.local_pick G z π).choose
  let H := fun l π => mark (z ∈ retained G (active π P) j x) *
      mark (G.label z l ∈ active π P) * U.pay π (A π) (G.label z l)
  refine le_trans ?_ (add_le_add
    (G.unit.mono fun π => U.partial_pay G (active π P) j x z π (A π)) le_rfl)
  change avg G.weight (fun π => ∑ l, U.pay π (A π) (G.label z l)) ≤
    avg G.weight (fun π => ∑ l, H l π) + _
  rw [avg_sum G.weight Finset.univ (fun l π => U.pay π (A π) (G.label z l)),
    avg_sum G.weight Finset.univ H]
  have hc : (2*q+p)*(32*m:ℝ) = ∑ _l : Slot m, (2*q+p) := by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,slot_card];push_cast;ring
  rw [hc,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  have h1 := h.single hz (site_primary hz) l
  have h2 := h.lost hb hz
  have h3 (π : Perm ι) : U.pay π (A π) (G.label z l) ≤ H l π +
      mark (z ∉ retained G (active π P) j x) + mark (G.label z l ∉ active π P) := by
    have hl := U.le π (A π) (G.label z l)
    by_cases a : z ∈ retained G (active π P) j x <;>
      by_cases b : G.label z l ∈ active π P <;> simp [H,a,b,-mem_active] <;> linarith
  have h4 := G.unit.mono h3
  rw [avg_add,avg_add] at h4
  unfold chance at h1 h2
  exact h4.trans (by linarith only [h1,h2])

end Panel
end Bulk.Net
