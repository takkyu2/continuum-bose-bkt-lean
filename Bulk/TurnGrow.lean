module

public import Bulk.TurnDemand

/-! # A density sized multiplicity with constants independent of the density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}



variable {u : ℕ} {r ξ ρ : ℝ}

lemma grow (h : Calibrated b u) (i : ℕ) : Calibrated b (u*64^i) := by
  obtain ⟨J,a,e,q,K,h,rfl⟩ := h
  have hu : 2^(6*J) ≤ 2^(6*(J+i)) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨J+i,a,e,q,K,?_,?_⟩
  · have d := h.budget
    refine ⟨⟨d.wide,d.growth,d.ppos,d.qpos,d.half,d.fault,d.price,?_,d.large,?_⟩,
      h.start.trans (Nat.le_add_right _ _),h.level.trans (Nat.le_add_right _ _),h.large,h.small,
      h.fit.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))⟩
    · exact d.enough.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (sq_nonneg _))
    · exact d.fits.trans (Nat.mul_le_mul_left 4 hu)
  rw [Nat.mul_add,pow_add,pow_mul 2 6 i]
  rfl

lemma multiplicity (h : Calibrated b u) (hξ : 0 < ξ) (hρ : 0 < ρ)
    (hl : 2*(u:ℝ)/ξ ≤ ρ) :
    ∃ m, Calibrated b m ∧ (m:ℝ)/ρ < ξ ∧ ξ/128*ρ ≤ m := by
  have hu : 0 < (u:ℝ) := by exact_mod_cast h.mpos
  have h1 : 1 ≤ ξ*ρ/(2*(u:ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ hξ] at hl
    linarith
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near h1 (by norm_num : (1:ℝ) < 64)
  rw [le_div_iff₀ (by positivity)] at hi
  rw [div_lt_iff₀ (by positivity),pow_succ] at hi'
  refine ⟨_,grow h i,?_,?_⟩
  · rw [div_lt_iff₀ hρ]
    push_cast
    linarith [mul_pos hρ hξ]
  · push_cast; linarith

lemma trials_linear (hr : 0 < r) (hr' : r ≤ 1) (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m : ℕ, 1 ≤ m → Tail m (4*(M*m)) r p := by
  obtain ⟨M,hM,h⟩ := trials_exist 1 hr hr' hp
  refine ⟨M,hM,fun m hm => ?_⟩
  have hn : 0 ≤ 1-r/2 := by linarith
  unfold Tail at *
  rw [Nat.mul_one] at h
  have hle : (2:ℝ)^8*(1-r/2)^(4*M) ≤ 1 := by linarith
  rw [← Nat.mul_assoc, pow_mul (2:ℝ) 8 m,pow_mul (1-r/2) (4*M) m,← mul_pow]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity) hle (by omega : m ≠ 0))
    (by norm_num)) h

end Bulk.Turn
