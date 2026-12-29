module

public import Bulk.FlockFloor
public import Bulk.PillarMargin

/-! # The local tests and gate parameters can be chosen for each fixed rank -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Block Net Wire Classical Filter
variable {r b m J K d j k : ℕ} [NeZero r] {p q a : ℝ}

structure Specs (r b J : ℕ) (a p q : ℝ) (K : ℕ) : Prop where
  engine : Engine b J a p q K
  tests : r ≤ 2^(6*J)
  spare : 512 ≤ seed r * 2^J
  tiny : q ≤ seed r / 65536
  price : p + 2*q ≤ seed r / 8

lemma tiny_defect (r b : ℕ) [NeZero r] :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ q ≤ seed r/65536 ∧ (b:ℝ)^6 * (8*p)^8 ≤ q ∧
      9*q ≤ p^4 ∧ p + 2*q ≤ seed r/8 := by
  obtain ⟨p,q,hp,hq,h₁,h₂,h₃,h₄⟩ := strong_defect b
  have hv := seed_pos r
  have he := seed_bound r
  have h5 := pow_le_of_le_one hv.le he (by decide : (4:ℕ) ≠ 0)
  have h6 := pow_le_pow_of_le_one hv.le he (by decide : (4:ℕ) ≤ 8)
  refine ⟨p*seed r,q*seed r^4,by positivity,by positivity,?_,?_,?_,?_⟩
  · linarith only [mul_le_mul h₁ h5 (by positivity) (by norm_num)]
  · rw [← mul_assoc 8,mul_pow,← mul_assoc]
    exact mul_le_mul h₂ h6 (by positivity) hq.le
  · rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₃ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right h₄ hv.le,mul_le_mul_of_nonneg_left h5 hq.le]

lemma fix_scale (r : ℕ) [NeZero r] (h : Wide b a) (ha : (2:ℝ)^330 ≤ a)
    (hg : (b:ℝ)^7 * (2:ℝ)^512 * 2 ≤ a^8) :
    ∃ J p q K, Specs r b J a p q K := by
  obtain ⟨p,q,hp,hq,h1,h2,h3,h4⟩ := tiny_defect r b
  obtain ⟨K,hK⟩ := exists_nat_gt (72/q^2)
  obtain ⟨J,hJ,hl,hk,hc⟩ := big_start b (max K r)
    (max (max (256 * fee b a * K) (4608 * fee b a / q^2)) (512/seed r))
  have h5 := Nat.pow_le_pow_right (show 0 < 2 by decide) (show J ≤ 6*J by omega)
  obtain ⟨hk,hr⟩ := max_le_iff.mp hk
  obtain ⟨hc,h8⟩ := max_le_iff.mp hc
  obtain ⟨h6,h7⟩ := max_le_iff.mp hc
  have hh := seed_bound r
  refine ⟨J,p,q,K,⟨⟨?_,hJ,hl,ha,by linarith,h6⟩,h3,by linarith,hg⟩,
    hr.trans h5,(div_le_iff₀' (seed_pos r)).mp h8,h1,h4⟩
  refine ⟨h,?_,hp,hq,by linarith,h2,by linarith,?_,(div_le_iff₀ (by positivity)).mp hK.le,by omega⟩
  · exact le_trans (le_self_pow₀ (by norm_num) (by decide)) ha
  · exact (div_le_iff₀ (by positivity)).mp (h7.trans (by exact_mod_cast h5))

theorem specs (r : ℕ) [NeZero r] : ∃ b J a p q K, Specs r b J a p q K := by
  let a := (2:ℝ)^1014
  let b := (2:ℕ)^1024
  have hs : 960 * a ≤ b := by
    unfold a b
    rw [Nat.cast_pow,Nat.cast_ofNat]
    rw [show 1024 = 10+1014 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by norm_num : (960:ℝ) ≤ 2^10) (by positivity)
  have hg : (b:ℝ)^7 * (2:ℝ)^512 * 2 ≤ a^8 := by
    unfold a b
    rw [Nat.cast_pow,Nat.cast_ofNat]
    rw [← pow_mul,← pow_add,← pow_succ,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  obtain ⟨J,p,q,K,h⟩ := fix_scale r (b := b) (a := a)
    ⟨one_le_pow₀ (by norm_num),hs⟩ (pow_le_pow_right₀ (by norm_num) (by decide)) hg
  exact ⟨b,J,a,p,q,K,h⟩

end Bulk.Flock
