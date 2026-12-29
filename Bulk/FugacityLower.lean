module

public import Bulk.FugacityUpper
public import Bulk.FugacityGeometric
public import Bulk.FugacityStretch
public import Bulk.FugacityWindow

/-! # Exclude a downward jump by evaluating a later canonical recursion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fugacity

open Finset Filter Topology Tag LoopBounds AddOne
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L D q x z a c : ℝ} {n k : ℕ}

lemma later (hv : IsRepulsive v) (hL : 1 ≤ L) (hi : strength v ≤ 1)
    (hD : 0 < D) (hn : ((n+1:ℕ):ℝ) ≤ D * L^3)
    (hq : 0 < q) (h1 : q < 1) (ha : 0 ≤ a)
    (hs : ∀ j, j < n+1 → step (partZ v L) j ≤ Real.exp a)
    (hz : step (partZ v L) n ≤ z) (hu : (k:ℝ) ≤ 2*L^3)
    (hk : k*(cap (D+2)/L^3) ≤ q-z)
    (he : a*((n+1:ℕ):ℝ)+Real.log q * k ≤ -c * L^3) :
    ((n+1:ℕ):ℝ) / L^3 ≤ (∑' i, live L q i) +
        (D+2) * L^3 * (prefactor 1 * Real.exp (-c * L^3)) := by
  have hl := one_pos.trans_le hL
  have hD' : 0 < D+2 := by positivity
  have hn' : ((n+k+1:ℕ):ℝ) ≤ (D+2)*L^3 := by push_cast at *; linarith
  have hp := partZ_pos hv hl
  have ht := stretch (regular hv hL hD' hi hn')
    (div_nonneg (cap_pos hD').le (by positivity)) hz hk
  let A := prefactor 1 * Real.exp (-c*L^3)
  have hA : 0 ≤ A := mul_nonneg (prefactor_pos one_pos).le (Real.exp_pos _).le
  calc
    _ ≤ ((n+k+1:ℕ):ℝ) / L^3 := div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (by omega)) (by positivity)
    _ ≤ _ := recursion hv hL hD' hn'
    _ ≤ ∑ i ∈ range (n+k+1), (live L q i + A) := by
      refine sum_le_sum fun i h => ?_
      have hh := tail hp hq ha hs ht (mem_range.mp h)
      refine (mul_le_mul_of_nonneg_left hh (torus_nn _ _)).trans ?_
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul (torus_cap hL (Nat.succ_pos i))
        (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (prefactor_pos one_pos).le)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
      exact add_le_add (live_sum hL hq.le h1 _) (mul_le_mul_of_nonneg_right hn' hA)

theorem floor_all (hD : 0 < D) (hq : 0 < q) (h1 : q < 1)
    (h : z < q) (hx : series q < x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (v : Space → ℝ≥0∞) (n : ℕ), IsRepulsive v → strength v ≤ δ →
        x ≤ ((n+1:ℕ):ℝ) / L^3 → ((n+1:ℕ):ℝ) ≤ D*L^3 → z < step (partZ v L) n := by
  have hc := cap_pos (show 0 < D+2 by positivity)
  obtain ⟨r,a,c,hr,hr',ha,hc',hb,he⟩ := window hD hc hq h1 h
  obtain ⟨δ,hδ,ht⟩ := cap_all hD (Real.exp_pos a) (above_one hD (Real.one_lt_exp_iff.mpr ha))
  refine ⟨min δ 1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),ht,(tail_lim hq.le h1 hc' (D+2)).eventually
    (gt_mem_nhds hx),((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).const_mul_atTop hr).eventually
      (eventually_ge_atTop 1)] with L hL hs hu hV
  intro v n hv hi hd hn
  have hl := one_pos.trans_le hL
  obtain ⟨k,hk,hk',h₁⟩ := shift_length (by positivity) hc hr' hV hb
  have h₂ : a*((n+1:ℕ):ℝ)+Real.log q*k ≤ -c*L^3 := by
    have h₃ := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ L^3)
    linarith [mul_le_mul_of_nonneg_left hn ha.le, mul_le_mul_of_nonpos_left hk
      (Real.log_neg hq h1).le]
  obtain ⟨hi,hi'⟩ := le_min_iff.mp hi
  by_contra! hz
  refine hu.not_ge (hd.trans (later hv hL hi' hD hn hq h1 ha.le ?_ hz hk' h₁ h₂))
  exact fun j hj => hs v j hv hi ((Nat.cast_le.mpr hj).trans hn)

end Bulk.Fugacity
