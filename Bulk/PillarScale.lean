module

public import Bulk.PillarCore

/-! # Choose scales to tolerate a superlinear number of unusable vertices -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pillars

open Finset Classical Bulk.Block
variable {K R M b j : ℕ} {U C : Finset Point} {A : Point → Prop}

lemma enlarged {B B' : ℝ} (h : Stable A U C B) (hh : B ≤ B') : Stable A U C B' := by
  refine ⟨h.1,h.2.1,h.2.2.1,fun f D hD hf x hx y hy => ?_⟩
  exact (h.2.2.2 f D hD hf x hx y hy).trans
    (mul_le_mul_of_nonneg_right hh (sum_nonneg fun _ _ => hD _))

def span (b t : ℕ) := 18144*(b:ℝ)^(7*t)

theorem scaled {t : ℕ} (hb : 2 ≤ b) (ht : 0 < t)
    (he : 1024 * ∑ x ∈ descend b (14*t) 0, loss A x ≤ (b:ℝ)^(23*t)) :
    ∃ C, Stable A (descend b (14*t) 0) C (span b t) := by
  have hb' : 0 < b := by omega
  have h₁ : b^(3*t) < b^(10*t) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have h₂ : 2*b^(3*t) ≤ (b^(4*t))^2 := by
    rw [mul_comm,← pow_mul]
    exact (Nat.mul_le_mul_left _ hb).trans (by rw [← pow_succ];exact Nat.pow_le_pow_right hb' (by omega))
  have h₃ : b^(10*t) ≤ (b^(3*t)+1)*(b^(4*t))^2 := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_succ (b^(3*t))))
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right hb' (by omega)
  have h₄ : b^(10*t)*b^(4*t) = b^(14*t) := by rw [← pow_add];congr 1;omega
  rw [desc_grid h₄] at he ⊢
  have h : Sizes (b^(10*t)) (b^(4*t)) (b^(3*t)) := ⟨by positivity,h₁,h₂,h₃⟩
  obtain ⟨C,hC⟩ := stable h (by positivity) (A:=A) (by
    push_cast;rw [← pow_mul,← pow_add,show 3*t+10*t*2=23*t by omega];exact he)
  refine ⟨C,enlarged hC ?_⟩
  unfold span
  push_cast
  rw [show 7*t=4*t+3*t by omega,pow_add]
  have hx : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  linarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=3*t) hx)
    (pow_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b) (4*t))]

end Bulk.Pillars
