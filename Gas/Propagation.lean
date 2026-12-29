module

public import Gas.Sandwich
public import Gas.Decay

/-! # Geometric contraction implies a trace bound for finite twists -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.Block

open Phase Cut

variable {G E : Type*} [Group G] [Countable G] [MeasurableSpace E]
  {act : G → E → E} {μ ν : Measure E} {c : ℝ≥0∞} {ℓ : E → ℝ}
  {K : ℕ → E → E → ℝ≥0∞} {J r t : ℕ} {ω : G → ℝ}

theorem diagonal_cover
    (hF : IsFold act μ ν c) (hk : ∀ s, IsInvariantKernel act (K s)) (hℓ : Measurable ℓ)
    (hω : ∀ g X, ℓ (act g X) = ℓ X + ω g)
    (hf : ∀ s A B, mass act (K s) A B ≠ ∞)
    (hcomp : ∀ i k, 1 ≤ i → 1 ≤ k → ∀ A B, K (i+k) A B = ∫⁻ Y, K i A Y * K k Y B ∂μ)
    {s : ℕ} (hs : 1 ≤ s) (hsj : s < J) {κ : ℝ≥0∞}
    (h : portion ν J (fun s => mass act (K s)) (fun s => coh act ℓ (K s)) s ≤
      κ * (c * ∫⁻ A, mass act (K J) A A ∂ν)) :
    (∫⁻ A, mass act (K J) A A ∂ν) ≤
      (∫⁻ A, ∑' g, K J A (act g A) * ENNReal.ofReal (loss (ω g)) ∂ν) +
        κ * ∫⁻ A, mass act (K J) A A ∂ν := by
  have hC : (∫⁻ A, coh act ℓ (K J) A A ∂ν) ≤ κ * ∫⁻ A, mass act (K J) A A ∂ν := by
    rw [← ENNReal.mul_le_mul_iff_right hF.ne_zero hF.ne_top, mul_left_comm _ κ,
      ← lintegral_const_mul' _ _ hF.ne_top]
    have he := hcomp s (J-s) hs (by omega)
    rw [Nat.add_sub_of_le hsj.le] at he
    refine le_trans (lintegral_mono fun A => ?_) h
    refine (coh_chain hF (hk s) (hk (J-s)) he (hf s) (hf (J-s)) (hf J) hℓ hω A A).trans ?_
    exact lintegral_mono fun B =>
      mul_le_mul_right (coh_le (hf (J-s) B A) ℓ) (coh act ℓ (K s) A B)
  have hdiag : Measurable fun A => coh act ℓ (K J) A A :=
    (measurable_coh hF (hk J) hℓ).comp (measurable_id.prodMk measurable_id)
  refine le_trans ?_ (add_le_add le_rfl hC)
  rw [← lintegral_add_right _ hdiag]
  refine lintegral_mono fun A => ?_
  refine (cover (fun g => ℓ (act g A) - ℓ A) (hf J A A) 0).trans_eq ?_
  refine congrArg (· + coh act ℓ (K J) A A) ?_
  simp only [spent,hω,add_sub_cancel_left,sub_zero]

theorem time_blocks [SFinite ν]
    (hF : IsFold act μ ν c) (hk : ∀ s, IsInvariantKernel act (K s)) (hℓ : Measurable ℓ)
    (hω : ∀ g X, ℓ (act g X) = ℓ X + ω g)
    (hf : ∀ s A B, mass act (K s) A B ≠ ∞)
    (hcomp : ∀ i k, 1 ≤ i → 1 ≤ k → ∀ A B, K (i+k) A B = ∫⁻ Y, K i A Y * K k Y B ∂μ)
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hJ : t*(2*r) < J)
    {a δ : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    {W : E → E → ℝ≥0∞}
    (hcap : ∀ A b, W A b ≤ ENNReal.ofReal (1-a) * K (2*r) A b)
    (hcut : ∀ A b (g : E → ℝ), Measurable g → (∀ y k, g (act k y) = g y) →
      W A b ≤ ∫⁻ y, K r A y * K r y b * ENNReal.ofReal (loss (ℓ y - ℓ A - g y)) ∂μ)
    (hfin : (∫⁻ A, mass act (K J) A A ∂ν) ≠ ∞)
    (hE : ENNReal.ofReal ((1-δ)*(1-a)) *
      pair ν (mass act (K (2*r))) (mass act (K (J-2*r))) ≤
        pair ν (mass act W) (mass act (K (J-2*r)))) :
    (∫⁻ A, mass act (K J) A A ∂ν) ≤
      (∫⁻ A, ∑' g, K J A (act g A) * ENNReal.ofReal (loss (ω g)) ∂ν) +
        ENNReal.ofReal (δ+(1-δ)*a^t) * ∫⁻ A, mass act (K J) A A ∂ν := by
  have hm := fun i k (hi : 1 ≤ i) (hk' : 1 ≤ k) =>
    mass_chain hF (hk i) (hk k) (hcomp i k hi hk')
  have hc := fun i k (hi : 1 ≤ i) (hk' : 1 ≤ k) =>
    coh_chain hF (hk i) (hk k) (hcomp i k hi hk') (hf i) (hf k) (hf (i+k)) hℓ hω
  have hr' : 1 ≤ 2*r := by omega
  have hj := (Nat.le_mul_of_pos_left (2*r) ht).trans_lt hJ
  have he := hm (2*r) (J-2*r) hr' (by omega)
  rw [Nat.add_sub_of_le hj.le] at he
  have hn : c * (∫⁻ A, mass act (K J) A A ∂ν) =
      pair ν (mass act (K (2*r))) (mass act (K (J-2*r))) := by
    rw [← lintegral_const_mul' _ _ hF.ne_top]
    exact lintegral_congr fun A => he A A
  refine diagonal_cover hF hk hℓ hω hf hcomp (Nat.mul_pos ht hr') hJ ?_
  rw [hn]
  refine geometric (ν := ν) (P' := fun i => mass act (K i))
    (V := fun i => coh act ℓ (K i)) (H := mass act W)
    hF.ne_zero hF.ne_top (fun i => measurable_mass hF (hk i))
    (fun i => measurable_coh hF (hk i) hℓ) hm hc
    (fun s A B => coh_le (hf s A B) ℓ) ha ha1 hd hd1 (hf (2*r))
    (hn ▸ ENNReal.mul_ne_top hF.ne_top hfin) ?_ ?_ hE hr' ht hJ
  · intro A B
    simp only [mass,← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun g => hcap A _
  · intro A B
    have h1 := hcomp r r hr hr
    rw [← two_mul] at h1
    refine coh_credit hF (hk r) (hk r) h1 (hf r) (hf r) (hf (2*r)) hℓ hω A B ?_
    intro b
    have hpred : Measurable (predict act ℓ (K r) A) :=
      (measurable_predict hF (hk r) hℓ).comp measurable_prodMk_left
    exact hcut A b _ hpred (predict_act hF ℓ A)

end BoseGas2D.Gas.Block
