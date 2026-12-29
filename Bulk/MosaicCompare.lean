module

public import Bulk.MosaicExtend
public import Bulk.MosaicTune

/-! # Every collection of local tests is controlled by one global maximum -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net
open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m j k K l J d : ℕ}
    {G : Network ι V b m} {P R T : Finset ι} {x y z : Point} {a p q ε η : ℝ}

namespace Panel

variable (U : Panel ι)

theorem enough (h : Plan b J a p q K) (G : Network ι V b (2^(6*J))) (j : ℕ) (x : Point) :
    U.Proved G j x (pinsAt K j) (margin p q J j) := by
  induction j using Nat.strong_induction_on generalizing x with
  | ind j ih =>
    rcases le_or_gt j J with hj|hj
    · exact U.initial G h.budget x (pins_min _ _) (margin_nn h _)
        (by unfold smallTol;positivity) (scale_initial hj h.fit) (initial_fit p q hj)
    have h1 := h.start
    let k := j / 2
    have hk : k < j := by unfold k;omega
    have hk' : j ≤ 3*k := by unfold k;omega
    obtain ⟨d,hd,hv,he⟩ := short_level h.budget.bpos (h.level.trans hj.le) hk'
    have hc : 256 * fee b a * K ≤ ((2^(6*J):ℕ):ℝ) := by
      push_cast
      exact h.fit.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    refine U.extend G h.budget x hk.le hd (N := requests j) (by unfold requests;positivity)
      (requests_tol j).ge (pins_step K (by omega) (by unfold k;omega)) (margin_nn h _)
      (by unfold tol;positivity) (scale_step hk' hc h.large)
      (margin_cost h hj hk hd hv he) (ih k hk)

theorem compare_all (h : Refined b m ε) (G : Network ι V b m) (j : ℕ) (x : Point) :
    U.total G j x ≤ avg G.weight (fun π => U.score π (labels G (sites G j x))) +
      ε * cap b m j := by
  obtain ⟨J,a,p,q,K,h,rfl,hc⟩ := h
  obtain ⟨P,_,hp⟩ := U.enough h G j x
  refine hp.trans (add_le_add (G.unit.mono fun π => U.mono π ?_)
    (mul_le_mul_of_nonneg_right ((margin_max p q J j).trans hc) (G.cap h.budget.bpos j).le))
  exact Finset.inter_subset_left.trans (labels_mono G (retained_sub G _ _ _))

end Panel
end Bulk.Net
