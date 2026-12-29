module

public import Bulk.PillarEngine
public import Bulk.PillarTop

/-! # The energy budget holds beyond a fixed onset -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net

open Block Wire Classical Filter

variable {b m j k K J t : ℕ} {a p q w : ℝ}

lemma Engine.room (h : Engine b J a p q K) (c : ℝ) (_hc : 0 ≤ c) :
    ∀ᶠ t : ℕ in atTop, c * (b:ℝ)^(7*t) * ((2 * pinsAt K (8*t) : ℕ):ℝ)
      ≤ a^(8*t)*q^2 := by
  have hq := h.plan.budget.qpos
  obtain ⟨u,hu⟩ := exists_nat_gt (c * 2 * K / q^2)
  filter_upwards [eventually_ge_atTop u] with t ht
  have h1 : c * 2 * K ≤ 2^t*q^2 :=
    (div_le_iff₀ (by positivity)).mp (hu.le.trans (by
      exact_mod_cast (ht.trans (Nat.lt_two_pow_self (n := t)).le)))
  have h2 := pow_le_pow_left₀ (by positivity) h.gain t
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg q)
  unfold pinsAt
  push_cast
  rw [show 64*(8*t) = 512*t by ring]
  linarith only [h3,mul_le_mul_of_nonneg_left h1
    (show 0 ≤ (b:ℝ)^(7*t) * (2:ℝ)^(512*t) by positivity)]

theorem Engine.guard (h : Engine b J a p q K) :
    ∀ᶠ t : ℕ in atTop,
      Guard b (2^(6*J)) K (8*t) (14*t) (2 * pinsAt K (8*t)) a p q (Pillars.span b t) := by
  have hb := h.plan.budget
  have ha := hb.wide.pos
  let m := (2:ℕ)^(6*J)
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by unfold m;exact pow_pos (by decide : (0:ℕ) < 2) _)
  have hf : 0 ≤ 256 * fee b a := by unfold fee;positivity
  filter_upwards [eventually_ge_atTop (42*b+1),h.room (18144*(4/m)*72) (by positivity),
    h.room (256 * fee b a) hf] with t ht h1 h2
  refine ⟨hb,h.price,h.tiny,top_cost ht hb.qpos.le hb.half,?_,?_,by unfold Pillars.span;positivity,?_⟩
  · unfold Pillars.span
    refine le_trans ?_ h1
    unfold m
    push_cast;exact le_of_eq (by ring)
  · have hz : (1:ℝ) ≤ b := by exact_mod_cast hb.bpos
    have he : 256 * fee b a ≤ 256 * fee b a * (b:ℝ)^(7*t) :=
      le_mul_of_one_le_right hf (one_le_pow₀ hz)
    refine ((mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans h2).trans ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hm
  · have hk := hb.anchor_pos
    exact (Nat.le_mul_of_pos_left _ hk).trans ((pins_min _ _).trans
      (Nat.le_mul_of_pos_left _ (by decide)))

end Bulk.Net
