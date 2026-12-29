module

public import Bulk.SurgeChernoff
public import Bulk.FlockProgram
public import Bulk.TurnGrow

/-! # Rank statistics — An arbitrarily high fixed density with the same separation of scales -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Many

open Flock (ranked ranked_nn powerR_sum ProgramR)
open Surge
variable {zRank : ℕ} [NeZero zRank]

open Block Route Classical

variable {u b m : ℕ} {p ξ ρ : ℝ}

def Strong (zRank b m : ℕ) := ∃ J a e q K, Flock.Specs zRank b J a e q K ∧ m = 2^(6*J)

omit [NeZero zRank] in
lemma Strong.cal (h : Strong zRank b m) : Calibrated b m := by
  obtain ⟨J,a,e,q,K,h,rfl⟩ := h
  exact ⟨J,a,e,q,K,h.engine.plan,rfl⟩

lemma start (zRank : ℕ) [NeZero zRank] : ∃ b u, Strong zRank b u := by
  obtain ⟨b,J,a,p,q,K,h⟩ := Flock.specs zRank
  exact ⟨b,_,J,a,p,q,K,h,rfl⟩

lemma Strong.large (h : Strong zRank b m) (hp : 0 ≤ p) (he : (b:ℝ)^6 * (2*p) ≤ η) :
    ∃ k : ℕ, ∀ t ≥ k, ProgramR zRank b m t ∧ Sound b t p := by
  have hb := h.cal.bpos
  obtain ⟨J,a,e,q,K,h,rfl⟩ := h
  apply Filter.eventually_atTop.mp
  filter_upwards [h.engine.guard, Filter.eventually_ge_atTop (42*b+1)] with t ht ht'
  exact ⟨⟨by omega,J,a,e,q,K,rfl,h,ht⟩,by omega,ht',hp,he⟩

lemma grow (h : Strong zRank b u) (i : ℕ) : Strong zRank b (u*64^i) := by
  obtain ⟨J,a,e,q,K,⟨⟨h,h1,h2,h3⟩,h4,h5,h6,h7⟩,rfl⟩ := h
  have hu : 2^(6*J) ≤ 2^(6*(J+i)) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨J+i,a,e,q,K,⟨⟨?_,h1,h2,h3⟩,h4.trans hu,?_,h6,h7⟩,?_⟩
  · have d := h.budget
    refine ⟨⟨d.wide,d.growth,d.ppos,d.qpos,d.half,d.fault,d.price,?_,d.large,?_⟩,
      h.start.trans (Nat.le_add_right _ _),h.level.trans (Nat.le_add_right _ _),h.large,h.small,
      h.fit.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))⟩
    · exact d.enough.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (sq_nonneg _))
    · exact d.fits.trans (Nat.mul_le_mul_left 4 hu)
  · exact h5.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)) (Flock.seed_pos _).le)
  rw [Nat.mul_add,pow_add,pow_mul 2 6 i]
  rfl

lemma multiplicity (h : Strong zRank b u) (hξ : 0 < ξ) (hρ : 0 < ρ)
    (hl : 2*(u:ℝ)/ξ ≤ ρ) :
    ∃ m, Strong zRank b m ∧ (m:ℝ)/ρ < ξ ∧ ξ/128*ρ ≤ m := by
  have hu : 0 < (u:ℝ) := by exact_mod_cast h.cal.mpos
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

end Bulk.Many
