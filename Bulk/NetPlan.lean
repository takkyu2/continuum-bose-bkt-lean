module

public import Bulk.NetError
public import Bulk.NetShort

/-! # The largest cycle of the network at arbitrary depth -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {b m j k K J d : ℕ} {a p q : ℝ}


structure Plan (b J : ℕ) (a p q : ℝ) (K : ℕ) : Prop where
  budget : Budget b (2^(6*J)) a p q K
  start : 15 ≤ J
  level : (12*b)*(3*b) ≤ J
  large : (2:ℝ)^330 ≤ a
  small : p + 2*q ≤ 1/8
  fit : 256 * fee b a * K ≤ 2^J

lemma Plan.cost (h : Plan b J a p q K) (hj : J < j) (hk : k < j)
    (hd : d ≤ k) (hv : vol b d ≤ (2:ℝ)^j) (he : 2*j ≤ 2^d) :
    allowance k + charge b (2^(6*J)) j d k (tol j) (tol j) q ≤ allowance j := by
  have h1 := h.start.trans hj.le
  have h2 := price_scalar (dyadic_big h1) (small_capacity hj.le hv)
  have h3 := fine_small h.budget.qpos.le h.budget.half he
  have h4 := fine_small h.budget.qpos.le h.budget.half
    (he.trans (Nat.pow_le_pow_right (by decide) hd))
  unfold charge sliceError boost tol
  rw [mul_comm 20 j,pow_mul (2:ℝ) j 20]
  refine le_trans (add_le_add le_rfl (add_le_add (add_le_add h2 h3) h4)) ?_
  refine le_trans (le_of_eq ?_) (allowance_increment h1 hk)
  ring

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]

theorem Plan.enough (h : Plan b J a p q K) (G : Network ι V b (2^(6*J))) (j : ℕ) (x : Point) :
    Enough G j x (pinsAt K j) (allowance j) := by
  induction j using Nat.strong_induction_on generalizing x with
  | ind j ih =>
    rcases le_or_gt j J with hj|hj
    · exact initial G h.budget x (pins_min _ _) (allowance_nn _)
        (by unfold smallTol;positivity) (scale_initial hj h.fit) (tol_initial h.start hj h.small)
    have h1 := h.start
    let k := j / 2
    have hk : k < j := by unfold k;omega
    have hk' : j ≤ 3*k := by unfold k;omega
    obtain ⟨d,hd,hv,he⟩ := short_level h.budget.bpos (h.level.trans hj.le) hk'
    have hc : 256 * fee b a * K ≤ ((2^(6*J):ℕ):ℝ) := by
      push_cast
      exact h.fit.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    refine extend G h.budget x hk.le hd (N := requests j) (by unfold requests;positivity)
      (requests_tol j).ge (pins_step K (by omega) (by unfold k;omega)) (allowance_nn _)
      (by unfold tol;positivity) (scale_step hk' hc h.large)
      (h.cost hj hk hd hv he) (ih k hk)

theorem Plan.cycle (h : Plan b J a p q K) (G : Network ι V b (2^(6*J))) (j : ℕ) (x : Point) :
    potential G j x ≤ avg G.weight (fun π => peak G π Finset.univ) +
      cap b (2^(6*J)) j / 32 := by
  obtain ⟨P,_,hp⟩ := h.enough G j x
  refine hp.trans (add_le_add (G.unit.mono fun π => peak_mono G π (Finset.subset_univ _)) ?_)
  exact (mul_le_mul_of_nonneg_right (allowance_le j) (G.cap h.budget.bpos j).le).trans
    (le_of_eq (by ring))

end Bulk.Net
