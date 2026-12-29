module

public import Bulk.HalfExponent
public import Bulk.HalfBins

/-! # Short time and spatial scales for simultaneous cooling and dilution -/

@[expose] public section
noncomputable section
open scoped ENNReal
namespace Bulk.Half

variable {D L T t η ε k u : ℝ}

lemma choose_pow {x a : ℝ} (ha : 0 < a) (h : 4*a ≤ x) :
    ∃ p : ℕ, 2 ≤ p ∧ a ≤ x/2^p ∧ x/2^p ≤ 2*a := by
  have h₁ : 4 ≤ x/a := (le_div_iff₀ ha).mpr h
  obtain ⟨p,hl,hu⟩ := exists_nat_pow_near (show 1 ≤ x/a by linarith) (one_lt_two : (1:ℝ) < 2)
  refine ⟨p,?_,?_,?_⟩
  · by_contra he
    have hx : (2:ℝ)^(p+1) ≤ 2^2 := pow_le_pow_right₀ one_le_two (by omega)
    linarith
  · rw [le_div_iff₀ ha] at hl
    rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ ha,pow_succ] at hu
    rw [div_le_iff₀ (by positivity)]
    linarith

lemma choose_time (hη : 0 < η) (hk : 1 ≤ k) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (v : Space → ℝ≥0∞) (D T : ℝ), 0 < D → 0 < T →
      R*T ≤ D^2 → R*(D*strength v) ≤ 1 →
      ∃ (q : ℕ) (t : ℝ), 0 < t ∧ 2^(q+2)*t = 1/T ∧ k ≤ t*D^2 ∧
        17 * insertionCost v (D^3) T 2 ≤ Real.exp (2*η)^(2^(q+1)) := by
  let B := 204*(64*k)^2 / η^3
  let R := max (4*k) (max (4*B*k) (8*k/η))
  have hk0 := one_pos.trans_le hk
  have hR : 4*k ≤ R := le_max_left _ _
  refine ⟨R,by linarith,fun v D T hD hT hc hi => ?_⟩
  have hm : R ≤ (1/T)*D^2 := by rw [one_div,inv_mul_eq_div,le_div_iff₀ hT]; exact hc
  have hscale : 4 * (k/D^2) ≤ 1/T := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact hR.trans hm
  obtain ⟨p,hp,ha,hb⟩ := choose_pow (by positivity : 0 < k/D^2) hscale
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, p = q+2 := ⟨p-2,by omega⟩
  let t := 1/T/2^(q+2)
  have ht : 0 < t := by unfold t; positivity
  have he : 2^(q+2)*t = 1/T := mul_div_cancel₀ _ (by positivity)
  refine ⟨q,t,ht,he,(div_le_iff₀ (by positivity)).mp ha,?_⟩
  let m := (2:ℕ)^(q+1)
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hu : (1/T)*D^2 ≤ 4*m*k := by
    have htm : t*D^2 ≤ 2*k := by
      rw [← mul_div_assoc] at hb
      exact (le_div_iff₀ (by positivity)).mp hb
    rw [← he,show (2:ℝ)^(q+2) = 2*m by unfold m; push_cast; rw [pow_succ']]
    linarith [mul_le_mul_of_nonneg_left htm (Nat.cast_nonneg (α:=ℝ) m)]
  have hB : B ≤ m := by
    have hR' : 4*B*k ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    have h := hR'.trans (hm.trans hu)
    exact le_of_mul_le_mul_right (by linarith : B*k ≤ (m:ℝ)*k) hk0
  have hd : 0 ≤ D*strength v := mul_nonneg hD.le ENNReal.toReal_nonneg
  have hi' : 8*k*(D*strength v) ≤ η := by
    have hr : 8*k/η ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
    have h := (mul_le_mul_of_nonneg_right hr hd).trans hi
    rw [div_mul_eq_mul_div,div_le_iff₀ hη,one_mul] at h
    exact h
  apply root_cost v hη hm1 hk hD hT hu _ hi'
  rw [mul_comm (η^3)]
  exact (div_le_iff₀ (by positivity : 0 < η^3)).mp hB

lemma choose_space (hε : 0 < ε) : ∃ u : ℝ, 2 ≤ u ∧ 128 ≤ ε * u^3 := by
  let u := max 2 (128/ε)
  have hu : 2 ≤ u := le_max_left _ _
  have hu' : 1 ≤ u := by linarith
  have h : 128 ≤ u * ε := (div_le_iff₀ hε).mp (le_max_right _ _)
  refine ⟨u,hu,h.trans ?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ hu' (by decide : (3:ℕ) ≠ 0)) hε.le

lemma size_controls (hD : 0 < D) (hL : 0 < L) (ht : 0 < t) (hη : 0 < η)
    (hε : 0 < ε) (hu : 2 ≤ u) (he : 128 ≤ ε*u^3) (hbox : u ≤ D*L)
    (hsize : (2*u/η)^2 ≤ t*D^2) {n : ℕ} (hn : D^3*L^3/2 ≤ ((n+1:ℕ):ℝ)) :
    (2:ℝ) ≤ ((n+1:ℕ):ℝ) ∧ 1 ≤ ε*((n+1:ℕ):ℝ)/8 ∧
    (Fintype.card (Palette L (η*Real.sqrt t/2)):ℝ) ≤ ε*((n+1:ℕ):ℝ)/8 := by
  have hu0 : 0 < u := by linarith
  have hN : u^3 ≤ 2*((n+1:ℕ):ℝ) := by
    have h := pow_le_pow_left₀ hu0.le hbox 3
    rw [mul_pow] at h
    linarith
  refine ⟨by linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hu 3],
    by linarith [mul_le_mul_of_nonneg_left hN hε.le],?_⟩
  let a := η*Real.sqrt t/2
  have ha : 0 < a := by unfold a; positivity
  have hw : u ≤ a*D := by
    have h : 2*u/η ≤ Real.sqrt t * D := by
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
      rw [mul_pow,Real.sq_sqrt ht.le]
      exact hsize
    rw [div_le_iff₀ hη] at h
    unfold a
    linarith
  have hz : L/a ≤ D*L/u := by
    rw [div_le_div_iff₀ ha hu0]
    linarith [mul_le_mul_of_nonneg_left hw hL.le]
  have hz' : 1 ≤ D*L/u := by rw [le_div_iff₀ hu0,one_mul]; exact hbox
  have hj : L/a+1 ≤ 2*(D*L)/u := by rw [mul_div_assoc]; linarith
  refine (bins_count ha hL).trans ((pow_le_pow_left₀ (by positivity) hj 3).trans ?_)
  rw [div_pow,div_le_iff₀ (by positivity),mul_pow,mul_pow]
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) (n+1))]

end Bulk.Half
