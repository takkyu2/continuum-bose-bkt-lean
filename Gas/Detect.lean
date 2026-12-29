module

public import Gas.Probe

/-! # A large winding signal implies conditional cancellation -/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped ComplexConjugate

namespace BoseGas2D.Gas.Phase

open Planar Currents

variable {n M : ℕ} [NeZero n]

theorem chord {x : ℝ} (hx : |x| ≤ 1/2) :
    4 * |x| ≤ ‖1 - eTurn (x : UnitAddCircle)‖ := by
  have h := Real.pi_pos
  have h1 : |Real.pi * x| ≤ Real.pi / 2 := by rw [abs_mul, abs_of_pos h]; nlinarith
  have h2 := Real.mul_abs_le_abs_sin h1
  rw [abs_mul, abs_of_pos h, ← mul_assoc, div_mul_cancel₀ _ h.ne'] at h2
  rw [norm_sub_rev, TurnExp.eTurn_coe, mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two,
    show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  linarith

theorem unit_dist {a : ℂ} (ha : ‖a‖ = 1) : ‖1 - a‖ ^ 2 = 2 * (1 - a.re) := by
  have h : ‖a‖ ^ 2 = 1 := by rw [ha, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  nlinarith

def rate (z : Plane) : ℝ := 1 - |z 0| ^ 2 / 8

def damp (M : ℕ) (z : Plane) (m : Mask n) (q : ℝ) : Prop :=
  Contracts (fun l : Coins n M => ph z m l) (fun l => divergence (current m l)) q

theorem rate_bounds {z : Plane} (hz : |z 0| ≤ 1/2) : 0 ≤ rate z ∧ rate z ≤ 1 := by
  unfold rate
  constructor <;> nlinarith [abs_nonneg (z 0), sq_nonneg |z 0|]

theorem damp_one (M : ℕ) (z : Plane) (m : Mask n) : damp M z m 1 := by
  intro g hg
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans_eq ?_)
  simp [ph, norm_mul, norm_wave, hg]

variable [NeZero M]

def holds (M : ℕ) (z : Edge n → ℝ) (m : Mask n) (q : ℝ) : Prop :=
  Contracts (fun l : Coins n M => line z m l) (fun l => divergence (current m l)) q

theorem holds_one (M : ℕ) (z : Edge n → ℝ) (m : Mask n) : holds M z m 1 := by
  intro g hg
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans_eq ?_)
  simp [line, norm_mul, norm_wave, hg]

theorem detect_line (m : Mask n) {z : Edge n → ℝ} {a : ℝ} (hz : |a| ≤ 1/2)
    (hbad : ¬holds M z m (1 - |a| ^ 2 / 8)) {W : (Edge n → UnitAddCircle) → ℂ} (hW : Measurable W)
    (hW1 : ∀ Y, ‖W Y‖ ≤ 1)
    (hflat : ∀ Y, W (Y + readField z) = eTurn (a : UnitAddCircle) * W Y) :
    ‖maskMean M m W 0 0‖ ≤ 1/4 := by
  have hr : 0 < |a| := by
    by_contra! h
    have he : 1 - |a| ^ 2 / 8 = 1 := by simp [le_antisymm h (abs_nonneg _)]
    exact hbad (he.symm ▸ holds_one M z m)
  obtain ⟨T,hT,hT1,h⟩ := formula (M := M) m hW hW1
  unfold holds Contracts at hbad
  push Not at hbad
  obtain ⟨g,hg,hbad⟩ := hbad
  let D (l : Coins n M) := divergence (current m l)
  let f (l : Coins n M) := line z m l * g (D l)
  have hnorm (l) : ‖f l‖ = 1 := by unfold f line; rw [norm_mul, hg, norm_wave, one_mul]
  have hdist : ∑ l, ‖1 - f l‖ ^ 2 ≤ total n M * (|a| ^ 2 / 4) := by
    simp_rw [unit_dist (hnorm _)]
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← Complex.re_sum]
    change (total n M) * (1 - |a| ^ 2 / 8) < (∑ l, f l).re at hbad
    unfold total at *
    linarith
  have hpart (d y) : part bitChar D f d y = part bitChar D (line z m) d y * g d := by
    rw [part, part, sum_mul]
    refine sum_congr rfl fun l _ => ?_
    split_ifs with h
    · unfold f; rw [h]; ring
    · simp
  have heq (d y) : part bitChar D (line z m) d y * conj (part bitChar D (line z m) d y) =
      part bitChar D f d y * conj (part bitChar D f d y) := by
    rw [hpart, ← ofReal_norm_sq, ← ofReal_norm_sq, norm_mul, hg, mul_one]
  have hzero : line (M := M) 0 m = (fun _ => 1) := by
    funext l
    simp [line, wave, lineSum, TurnExp.eTurn_zero]
  have h0 := h 0 0 (by intro Y; simp [show readField (0 : Edge n → ℝ) = 0 by ext; simp [readField], TurnExp.eTurn_zero])
  rw [AddCircle.coe_zero, TurnExp.eTurn_zero, one_mul, hzero] at h0
  have h1 := h z a hflat
  simp_rw [show (fun l : Coins n M => divergence (current m l)) = D by rfl, heq] at h1
  have hd := norm_integral_sub_le (D := D) hr continuous_bitChar integral_bitChar_mul_conj hT hT1
    (fun _ => 1) f
  have htot : 0 < total n M := total_pos
  have hupper : 2 / |a| * (∑ l, ‖1 - f l‖ ^ 2) +
      |a| / 4 * ((∑ _ : Coins n M, ‖(1:ℂ)‖ ^ 2) + ∑ l, ‖f l‖ ^ 2) ≤
      total n M * |a| := by
    simp only [hnorm, norm_one, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left hdist
      (by positivity : 0 ≤ 2 / |a|)) _).trans_eq ?_
    unfold total
    field_simp
    ring
  have hl : 4 * |a| * ‖maskMean M m W 0 0‖ ≤ |a| := by
    refine (mul_le_mul_of_nonneg_right (chord hz) (norm_nonneg _)).trans ?_
    rw [← norm_mul, sub_mul, one_mul, h1, h0, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htot)]
    exact (inv_mul_le_iff₀ htot).mpr (hd.trans hupper)
  exact (mul_le_mul_iff_right₀ hr).mp (by linarith)

theorem detect (m : Mask n) {z : Plane} (hz : |z 0| ≤ 1/2)
    (hbad : ¬damp M z m (rate z)) {W : (Edge n → UnitAddCircle) → ℂ} (hW : Measurable W)
    (hW1 : ∀ Y, ‖W Y‖ ≤ 1)
    (hflat : ∀ (Y Z : Edge n → UnitAddCircle), curl Z = 0 →
      W (Y + Z) = eTurn (∑ e, circuit n e • Z e) * W Y) :
    ‖maskMean M m W 0 0‖ ≤ 1/4 := by
  refine detect_line (z := step z) m hz hbad hW hW1 fun Y => ?_
  rw [← around (n := n)]
  exact hflat Y (field n z) (roll z)

end BoseGas2D.Gas.Phase
