module

public import Bulk.SpreadAdvance
public import Bulk.SpreadMass

/-! # Iteration up to a prescribed mesoscopic radius -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Spread

open MeasureTheory Finset Classical Metric
open scoped ENNReal
open FieldBound Local

variable {n m : ℕ} {A L r d M : ℝ} {v : Space → ℝ≥0∞}

variable {φ : Space → ℝ} {C : Rows n}

theorem steps (hv : Measurable v) (hL : 0 < L) (ha : 0 ≤ A) (hr : 0 < r)
    (hc : A*r^2 ≤ 1) (g : Seed φ A r M) (h : Safe C L A) (hi : Protect C φ)
    (h0 : Pays v L m C 1) (k : ℕ) :
    ∃ B : ℝ, ∃ ψ : Space → ℝ, ∃ D : Rows n, 0 ≤ B ∧ B*(4^k*r)^2*(2^k)^2 ≤ 1 ∧
      Seed ψ B (4^k*r) M ∧ Safe D L B ∧ Protect D ψ ∧ Pays v L m D (2^k) := by
  induction k with
  | zero => exact ⟨A,φ,C,ha,by simpa using hc,by simpa using g, h, hi, by simpa using h0⟩
  | succ k ih =>
    obtain ⟨B,ψ,D,hB,hc',hg,hu,hp,hd⟩ := ih
    have hx : 0 < 4^k * r := by positivity
    rw [pow_succ' (4:ℝ), pow_succ' (2:ℝ),mul_assoc (4:ℝ)]
    exact ⟨B/64,smooth _ ψ,update D B _,by positivity, by
      convert hc' using 1
      ring, hg.next hx, hu.next hx hB, hp.next hu hg hx,
      hd.next hv hu hB hL hx (one_le_pow₀ (by norm_num)) hc'⟩

theorem plateau (hv : Measurable v) (hL : 0 < L) (ha : 0 ≤ A) (hr : 0 < r)
    (hc : A*r^2 ≤ 1) (g : Seed φ A r M) (h : Safe C L A) (hi : Protect C φ)
    (h0 : Pays v L m C 1) (hM : 0 ≤ M) {t : ℝ} (ht : r ≤ t) :
    ∃ B : ℝ, ∃ D : Rows n, Safe D L B ∧
      (∀ i j, i ≠ j → ∀ X : Fin n → Space, ‖X i - X j‖ < t/4 → M / vol (2*t) ≤ D i X) ∧
      ∀ f, IsNice L f → bill L D f ≤ 512 * formEnergy L (energy v L m) f := by
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_div hr).mpr ht)
    (by norm_num : (1:ℝ) < 4)
  rw [le_div_iff₀ hr] at hk
  rw [div_lt_iff₀ hr,pow_succ' (4:ℝ),mul_assoc] at hk'
  obtain ⟨B,ψ,D,hB,hc',hg,hu,hp,hd⟩ := steps hv hL ha hr hc g h hi h0 k
  have hx : 0 < 4^k * r := by positivity
  have ht0 := hr.trans_le ht
  refine ⟨B/64,update D B _,hu.next hx hB, fun i j hij X hij' => ?_,fun f hf => ?_⟩
  · refine le_trans ?_ (hp.next hu hg hx i j hij X)
    rw [hg.plateau hx (by linarith)]
    refine div_le_div_of_nonneg_left hM (vol_pos (by positivity)) ?_
    rw [vol_eq (by positivity : 0 ≤ 2 * (4^k*r)),vol_eq (by positivity : 0 ≤ 2*t)]
    have h1 := vol_pos one_pos
    gcongr
  · have hp' := hd.next hv hu hB hL hx (one_le_pow₀ (by norm_num)) hc'
    exact (hp' f hf).trans (mul_le_mul_of_nonneg_right
      (factor_bound (by positivity)) (energy_pos hv hL hf m))

end Bulk.Spread
