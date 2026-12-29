module

public import Bulk.QuotaChain

/-! # Using the trace to add the expected number of successful trials -/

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

lemma add_trace [SFinite ν] (hc : c ≠ 0) (hc' : c ≠ ∞)
    (hp : ∀ i, Measurable (Function.uncurry (P i)))
    (hm : ∀ i k, 1 ≤ i → 1 ≤ k → ∀ A B, c * P (i+k) A B = conv ν (P i) (P k) A B)
    (hH : Measurable (Function.uncurry H)) (hV : Measurable (Function.uncurry V))
    (he : ∀ A B, c * Q A B = conv ν H (P s) A B + conv ν (P r) V A B)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hJ : r+s < J) :
    pair ν H (P (J-r)) + pair ν V (P (J-s)) ≤ pair ν Q (P (J-(r+s))) := by
  let l := J-(r+s)
  have hl : 1 ≤ l := by dsimp [l]; omega
  have h1 : c * pair ν H (P (J-r)) = pair ν (conv ν H (P s)) (P l) := by
    rw [show J-r=s+l by dsimp [l];omega,pair_scale ν hc' (hm s l hs hl),
      pair_slide ν hH (hp s) (hp l)]
  have h2 : c * pair ν V (P (J-s)) = pair ν (conv ν (P r) V) (P l) := by
    rw [show J-s=l+r by dsimp [l];omega,pair_scale ν hc' (hm l r hl hr),
      pair_comm ν hV (measurable_conv ν (hp l) (hp r)),pair_slide ν (hp l) (hp r) hV,
      pair_comm ν (hp l) (measurable_conv ν (hp r) hV)]
  rw [← ENNReal.mul_le_mul_iff_right hc hc',mul_add,h1,h2]
  exact pair_le ν hc' (fun A B => (he A B).ge)

lemma accumulate [SFinite ν] (hF : IsFold act μ ν c) (hk : ∀ i, IsInvariantKernel act (Y i))
    (hf : ∀ i A B, mass act (Y i) A B ≠ ∞)
    (hω : ∀ h k, ω (h*k) = ω h + ω k)
    (hcomp : ∀ i k, 1 ≤ i → 1 ≤ k → ∀ A B, Y (i+k) A B = ∫⁻ x, Y i A x * Y k x B ∂μ)
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hJ : t*r < J)
    (hH : Covers z u ω act (Y r) H) :
    ∃ V, Transfers z u t ω act (Y (t*r)) V ∧
      (t:ℝ≥0∞)*pair ν H (mass act (Y (J-r))) ≤ pair ν V (mass act (Y (J-t*r))) := by
  let P (i : ℕ) := mass act (Y i)
  have hm (i k : ℕ) (hi : 1 ≤ i) (hk' : 1 ≤ k) :=
    mass_chain hF (hk i) (hk k) (hcomp i k hi hk')
  have hp := fun i => measurable_mass hF (hk i)
  induction t, ht using Nat.le_induction with
  | base => exact ⟨H,by simpa using hH.start,by simp⟩
  | succ t ht ih =>
    rw [Nat.succ_mul] at hJ
    have hs := Nat.mul_pos ht hr
    obtain ⟨V,hV,h⟩ := ih (by omega)
    obtain ⟨Q,hQ,he⟩ := hV.chain hH.start ht hF (hk (t*r)) (hk r) (hf (t*r)) hω
      (hcomp _ _ hs hr)
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact ⟨Q,hQ,(add_le_add h le_rfl).trans (add_trace (P:=P) hF.ne_zero hF.ne_top
      hp hm hV.meas hH.meas he hs hr hJ)⟩

lemma quota_trace [SFinite ν] (hF : IsFold act μ ν c) (hk : ∀ i, IsInvariantKernel act (Y i))
    (hf : ∀ i A B, mass act (Y i) A B ≠ ∞)
    (hω : ∀ h k, ω (h*k) = ω h + ω k)
    (hcomp : ∀ i k, 1 ≤ i → 1 ≤ k → ∀ A B, Y (i+k) A B = ∫⁻ x, Y i A x * Y k x B ∂μ)
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hJ : t*r < J)
    (hH : Covers z u ω act (Y r) H) (hp : Quota z u t f) :
    (t:ℝ≥0∞)*pair ν H (mass act (Y (J-r))) ≤
      c * ∫⁻ A, ∑' g, Y J A (act g A) * ENNReal.ofReal (f (ω g)) ∂ν := by
  obtain ⟨V,hV,h⟩ := accumulate hF hk hf hω hcomp hr ht hJ hH
  have hs := Nat.mul_pos ht hr
  have he := hcomp (t*r) (J-t*r) hs (by omega)
  rw [Nat.add_sub_of_le hJ.le] at he
  let Q := fun _ _ : E => (0:ℝ≥0∞)
  have hQ : Transfers z u 0 ω act (Y (J-t*r)) Q :=
    ⟨measurable_const,fun _ _ _ _ => zero_le⟩
  rw [← lintegral_const_mul' _ _ hF.ne_top]
  exact h.trans (lintegral_mono fun A =>
    (le_add_right le_rfl).trans (hV.conv_le hQ ht hF (hk (t*r)) (hk (J-t*r)) (hf (t*r))
      hω he A A hp))

end Bulk.Roll
