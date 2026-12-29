module

public import Bulk.RotorConnect

/-! # Closing the trace with an unrestricted final segment -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical BoseGas2D.Gas.Block BoseGas2D.Gas.Cut
open scoped ENNReal

variable {z : Space} {u v J r s t : ℕ} {f : ℝ → ℝ}
    {G E : Type} [Group G] [Countable G] [MeasurableSpace E]
    {act : G → E → E} {ω : G → ℝ} {μ ν : Measure E} {c : ℝ≥0∞}
    {K M R H Q D V : E → E → ℝ≥0∞} {P Y : ℕ → E → E → ℝ≥0∞}

lemma close (hF : IsFold act μ ν c) (hk : ∀ i, IsInvariantKernel act (Y i))
    (hf : ∀ i A B, mass act (Y i) A B ≠ ∞)
    (hω : ∀ h k, ω (h*k) = ω h + ω k)
    (hcomp : ∀ i k, 1 ≤ i → 1 ≤ k → ∀ A B, Y (i+k) A B = ∫⁻ x, Y i A x * Y k x B ∂μ)
    (hs : 1 ≤ s) (hJ : s < J)
    (hV : Covers z u ω act (Y s) V)
    (hp : Cost z u f) :
    pair ν V (mass act (Y (J-s))) ≤
      c * ∫⁻ A, ∑' g, Y J A (act g A) * ENNReal.ofReal (f (ω g)) ∂ν := by
  have he := hcomp s (J-s) hs (by omega)
  rw [Nat.add_sub_of_le hJ.le] at he
  rw [← lintegral_const_mul' _ _ hF.ne_top]
  exact lintegral_mono fun A =>
    hV.conv_le (covers_zero hF (hk (J-s)) z ω) hF (hk s) (hk (J-s)) (hf s) hω he A A hp

lemma retain {X W B : ℝ≥0∞} {δ : ℝ} (ht : (t:ℝ)*δ ≤ 1/2)
    (hX : X ≠ ∞) (hB : B ≤ ENNReal.ofReal δ * X)
    (hW : X ≤ W + (t:ℝ≥0∞)*B) :
    ENNReal.ofReal (1/2:ℝ) * X ≤ W := by
  have ht' : (t:ℝ≥0∞)*B ≤ ENNReal.ofReal (1/2:ℝ) * X := by
    refine (mul_le_mul_right hB _).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ht) _
  rw [← ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top
    (ENNReal.ofReal_ne_top (r:=(1/2:ℝ))) hX),← add_mul,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    show (1/2:ℝ)+1/2=1 by norm_num,ENNReal.ofReal_one,one_mul]
  exact hW.trans (add_le_add le_rfl ht')

end Bulk.Roll
