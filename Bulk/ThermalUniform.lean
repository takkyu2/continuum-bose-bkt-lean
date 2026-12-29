module

public import Bulk.ThermalTilt

/-! # A density bound uniform over all interaction strengths -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Normal

open MeasureTheory Filter Topology
open BoseGas2D.Gas BoseGas2D.Gas.Disk
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {r t d L : ℝ}

def factor (r d : ℝ) := unitFactor * Real.exp (r*d+1)
def threshold (r d : ℝ) := min (d^2) (d^3 * (Real.exp (-d) / factor r d))

lemma factor_pos (r d : ℝ) : 0 < factor r d := mul_pos unit_pos (Real.exp_pos _)

lemma threshold_pos (r : ℝ) (hd : 0 < d) : 0 < threshold r d := by
  have h := factor_pos r d
  unfold threshold
  positivity

lemma sparse {x : ℝ} (hd : 0 < d) (ht : 0 < t) (hx : d ≤ x)
    (h : t*x^3 ≤ threshold r d) : t*x ≤ 1 ∧ factor r d * t ≤ Real.exp (-d) := by
  have hu := hd.trans_le hx
  have hf := factor_pos r d
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
  constructor
  · refine le_of_mul_le_mul_right ?_ (by positivity : 0 < x^2)
    rw [mul_assoc,← pow_succ',one_mul]
    exact h₁.trans (pow_le_pow_left₀ hd.le hx 2)
  · apply (le_div_iff₀' hf).mp
    apply le_of_mul_le_mul_left _ (show 0 < d^3 by positivity)
    rw [mul_comm _ t]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hx 3) ht.le).trans h₂

lemma cost_bound (hr : 0 < r) (hd : 0 < d) (ht : 0 < t)
    (htr : t ≤ r) (h : t * strength v ^ 3 ≤ threshold r d) :
    insertionCost v 1 1 t ≤ factor r d * t := by
  have hq : t*strength v ≤ r*d + 1 := by
    rcases le_total (strength v) d with hx|hx
    · exact (mul_le_mul htr hx (strength_nn _) hr.le).trans (by linarith)
    · exact (sparse hd ht hx h).1.trans (by nlinarith)
  rw [cost,factor,mul_right_comm unitFactor (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (mul_pos unit_pos ht).le

def ratio (v : Space → ℝ≥0∞) (t C c : ℝ) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∀ m j N : ℕ, (N : ℝ) ≤ t * L^3 →
    ∀ k ≤ N, torusPart v L 1 m j (N-k) ≤
      ENNReal.ofReal (C * Real.exp (-c*k)) * torusPart v L 1 m j N

theorem uniform (hr : 0 < r) (h : r < critical) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ v : Space → ℝ≥0∞, IsRepulsive v → ∀ t, 0 < t → t ≤ r →
        t * strength v ^ 3 ≤ threshold r d → ratio v t C d := by
  obtain ⟨B,d,hd,hb⟩ := tilt hr h
  let q := factor r d * r
  let C := headCost q d B
  have hq : 0 < q := mul_pos (factor_pos _ _) hr
  have h₁ : 1 ≤ C := one_le_pow₀ (le_max_left _ _)
  refine ⟨d,C,hd,one_pos.trans_le h₁,fun v hv t ht htr htv L hL m j N hN k hk => ?_⟩
  have hL' := one_pos.trans_le hL
  have hi := cost_bound hr hd ht htr htv
  rcases le_total (strength v) d with hsmall|hbig
  · have hx : insertionCost v 1 1 t ≤ q :=
      hi.trans (mul_le_mul_of_nonneg_left htr (factor_pos _ _).le)
    have hτ : t ≤ r * thermal 1 := by simpa [thermal] using htr
    have hbox : (1:ℝ)/1 ≤ L^2 := by nlinarith
    refine renewal_ratio (P := torusPart v L 1 m j) hq ?_ (hb v hsmall)
      (fun n hn hn' => return_rec hv hr hL' one_pos hbox m j n B hn'
        (((Nat.cast_le.mpr hn).trans hN).trans (mul_le_mul_of_nonneg_right hτ (by positivity))))
      (fun n hn i hi' => ?_) k N le_rfl hk
    · intro i hi'
      rw [weight]
      exact mul_nonneg (div_nonneg (vacuum_pos (Finset.mem_Icc.mp hi').1).le hr.le) (Real.exp_pos _).le
    · have hnn : (n:ℝ) ≤ t * 1 * L^3 := by
        rw [mul_one]
        exact (Nat.cast_le.mpr hn).trans hN
      exact (ratio_many hv one_pos hL' one_pos ht m j n hnn i hi').trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
          (cost_pos one_pos one_pos ht).le hx _)) _)
  · have hq' := hi.trans (sparse hd ht hbig htv).2
    have hNN : (N:ℝ) ≤ t * 1 * L^3 := by rwa [mul_one]
    refine (ratio_many hv one_pos hL' one_pos ht m j N hNN k hk).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    refine (pow_le_pow_left₀ (cost_pos one_pos one_pos ht).le hq' k).trans ?_
    rw [← Real.exp_nat_mul,mul_comm (k:ℝ)]
    exact le_mul_of_one_le_left (Real.exp_pos _).le h₁

end Bulk.Normal
