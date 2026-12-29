module

public import Bulk.FlockSpecs
public import Bulk.FlockExtend

/-! # Keeping the sum of all scale errors below the initial rank contribution -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Block Net Wire Classical Filter
variable {r b m J K d j k : ℕ} [NeZero r] {p q a : ℝ}

def reserve (J j : ℕ) := allowance (max J j) - allowance J

lemma reserve_nn (J j : ℕ) : 0 ≤ reserve J j := by
  have h := one_div_le_one_div_of_le (pow_pos (by norm_num : (0:ℝ) < 2) J)
    (pow_le_pow_right₀ (by norm_num) (le_max_left J j))
  simp only [one_div] at h
  unfold reserve allowance
  linarith

lemma Specs.reserve_le (hh : Specs r b J a p q K) (j : ℕ) :
    reserve J j ≤ seed r / 8 := by
  have h : ((2:ℝ)^J)⁻¹ ≤ seed r / 512 := by
    rw [← one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hh.spare]
  unfold reserve allowance
  linarith only [h,seed_pos r,show 0 < ((2:ℝ)^(max J j))⁻¹ by positivity]

lemma Specs.began (hh : Specs r b J a p q K) (hj : j ≤ J) :
    p + 2*q + sliceError j (smallTol J) ≤ seed r := by
  have ht : (2:ℝ)^j ≤ 2^J := pow_le_pow_right₀ (by norm_num) hj
  have hv : sliceError j (smallTol J) ≤ seed r/2 := by
    unfold sliceError boost smallTol
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),two_mul J,pow_add]
    linarith only [ht,mul_le_mul_of_nonneg_right hh.spare (show 0 ≤ (2:ℝ)^J by positivity)]
  linarith only [hh.price,hv,seed_pos r]

lemma extra (h : Plan b J a p q K) (hj : J < j) (hk : k < j)
    (hd : d ≤ k) (hv : vol b d ≤ (2:ℝ)^j) (he : 2*j ≤ 2^d) :
    reserve J k + Net.charge b (2^(6*J)) j d k (tol j) (tol j) q ≤ reserve J j := by
  unfold reserve
  rw [max_eq_right hj.le]
  have h1 := h.start.trans hj.le
  have h2 := price_scalar (dyadic_big h1) (small_capacity hj.le hv)
  have h3 := fine_small h.budget.qpos.le h.budget.half he
  have h4 := fine_small h.budget.qpos.le h.budget.half
    (he.trans (Nat.pow_le_pow_right (by decide) hd))
  unfold Net.charge sliceError boost tol
  rw [mul_comm 20 j,pow_mul (2:ℝ) j 20]
  refine le_trans (add_le_add le_rfl (add_le_add (add_le_add h2 h3) h4)) ?_
  have h0 : max J k < j := max_lt hj hk
  refine le_trans (le_of_eq ?_) (sub_le_sub (allowance_increment h1 h0) le_rfl)
  ring


variable {ι V : Type*} [Fintype ι] [DecidableEq ι]

theorem Specs.enough (hh : Specs r b J a p q K) (G : Network ι V b (2^(6*J))) (j : ℕ) (x : Point) :
    Ready r G j x (pinsAt K j) (reserve J j) := by
  have h := hh.engine.plan
  induction j using Nat.strong_induction_on generalizing x with
  | ind j ih =>
    rcases le_or_gt j J with hj|hj
    · exact initial_rank r G h.budget x hh.tests (pins_min _ _) (reserve_nn _ _)
        (by unfold smallTol;positivity) (scale_initial hj h.fit) (hh.began hj)
    have h1 := h.start
    let k := j / 2
    have hk : k < j := by unfold k;omega
    have hk' : j ≤ 3*k := by unfold k;omega
    obtain ⟨d,hd,hv,he⟩ := short_level h.budget.bpos (h.level.trans hj.le) hk'
    have hc : 256 * fee b a * K ≤ ((2^(6*J):ℕ):ℝ) := by
      push_cast
      exact h.fit.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    refine rank_step r G h.budget x hk.le hd (N := requests j) (by unfold requests;positivity)
      (requests_tol j).ge (pins_step K (by omega) (by unfold k;omega)) (reserve_nn _ _)
      (by unfold tol;positivity) (scale_step hk' hc h.large)
      (extra h hj hk hd hv he) (ih k hk)

end Bulk.Flock
