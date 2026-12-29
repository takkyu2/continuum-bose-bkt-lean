module

public import Bulk.FirthBound
public import Bulk.NearIdealBand
public import Bulk.TidePhysical

/-! # Simultaneous long-cycle packing in the particle window of the stiffness theorem -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.NearIdeal
open MeasureTheory Finset
open scoped ENNReal Nat
open Filter Topology
variable {v : Space → ℝ≥0∞} {L T ρ ε Δ d D a c : ℝ} {n N : ℕ}

open Kernel Limit LoopBounds Half Lagoon Tide Channel
open BoseGas2D.Gas (orbit)
open Classical



theorem long_packing {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {ε θ : ℝ} (he : 0 < ε) (he' : ε < 1) (hθ : 0 < θ) :
    let Δ := 1 - (1-ε)^(3/2:ℝ)
    ∃ d₀ ζ A u c δ : ℝ, 0 < d₀ ∧ 0 < ζ ∧ 4 ≤ A ∧ 0 < u ∧ 0 < c ∧ 0 < δ ∧
    ∀ (d T : ℝ) (k : ℕ), 0 < d → d ≤ d₀ → 0 < T → θ*d ≤ (√T)^3 → T ≤ (1-ε)*idealTemperature d →
    1 ≤ k → (k:ℝ)*(1/T)*d ≤ δ →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n m : ℕ) (O : Fin m → Space) (b : ℝ),
    L₀ ≤ L → |(n:ℝ)/(d*L^3)-1| ≤ Δ/8 → 0 < m → 0 < b → d*b^3 ≤ ζ →
    let R := A/√d
    b ≤ 2*R → (∀ p, (∑ j, if torusNorm L (p-O j) < 4*R then (1:ℝ≥0∞) else 0) ≤ 1) →
    (∀ j, Metric.ball (O j) R ⊆ cell L) →
    (n ! : ℝ≥0∞)⁻¹ * (∫⁻ X in {X : Fin n → Space | ∀ i, X i ∈ cell L}, ∑ π : Perm (Fin n),
      (if ∃ S : Finset (Fin n), m*u/√d ≤ S.card ∧ ∀ i ∈ S, k < (orbit π i).card ∧
        (∃ j, torusNorm L (X i-O j) < 2*R) ∧ ∀ l ∈ S, i ≠ l → b ≤ torusNorm L (X l-X i)
        then 0 else 1) * ∑' w : Fin n → Fin 3 → ℤ, ENNReal.ofReal
        (planeKernel v L (1/T) X (fun i => X (π i) + period L (w i)))) ≤
      ENNReal.ofReal (Real.exp (-(c*(d/T)*(m*u/√d)))) * ENNReal.ofReal (partitionFunction v L T n 0).re := by
  intro Δ
  obtain ⟨hΔ,hΔ'⟩ : 0 < Δ ∧ Δ < 1 := deficit_range he he'
  obtain ⟨ζ,A,u,c,δ,hζ,hA,_,hu,hc,hδ,h⟩ := Firth.bound hv hi
    (show 0 < Δ/256 by positivity) (by linarith) (show 0 < 2/θ by positivity) 8
  obtain ⟨d₀,h₀,h⟩ := dilute_iff.mp h
  let t := 1+Δ/4
  have ht : 0 < t := by unfold t;positivity
  have htl : 1 ≤ t := by unfold t;linarith
  have htu : t ≤ 2 := by unfold t;linarith
  have ha : 4 ≤ A/√t := by
    have hr : √t ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨d₀/t,ζ/t,A/√t,u/√t,c*t,δ/t,by positivity,by positivity,ha,
    by positivity,by positivity,by positivity,?_⟩
  intro d T k hd hd' hT hl ht' hk hk'
  have hlo : critical*(√T)^3 ≤ t*d := (capacity he' hd hT ht').trans
    (mul_le_mul_of_nonneg_right (by linarith : 1-Δ ≤ t) hd.le)
  have hup : t*d ≤ 2/θ*(√T)^3 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hθ]
    linarith only [hl,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htu hd.le) hθ.le]
  let p : Scale (2/θ) := ⟨t*d,T,mul_pos ht hd,hT,hlo,hup⟩
  have hd₀ : p.d ≤ d₀ := (le_div_iff₀' ht).mp hd'
  have hs : k*p.ratio ≤ δ :=
    (le_of_eq (show k*p.ratio = (k*(1/T)*d)*t by
      unfold Scale.ratio Scale.time p;ring)).trans ((le_div_iff₀ ht).mp hk')
  obtain ⟨L₀,hL⟩ := eventually_atTop.mp (h p hd₀ k hk hs)
  refine ⟨max 1 L₀,le_max_left _ _,?_⟩
  intro L n m O b hl' hn hm hb hb₃ R hr hsep hO
  have hpos := one_pos.trans_le (max_le_iff.mp hl').1
  have hr' : R = A/√p.d := by
    change A/√t/√d = A/√(t*d)
    rw [Real.sqrt_mul ht.le];ring
  have hb' : p.d*b^3 ≤ ζ := by
    change t*d*b^3 ≤ ζ
    rw [mul_assoc];exact (le_div_iff₀' ht).mp hb₃
  have hm' : target m u p.d = m*(u/√t)/√d := by
    unfold target
    change (m:ℝ)*u/√(t*d) = _
    rw [Real.sqrt_mul ht.le];ring
  rw [hr'] at hr hsep hO ⊢
  have htr := hL L (max_le_iff.mp hl').2 hpos n m O b (inside hΔ hΔ' hd hpos
    (capacity he' hd hT ht') hn) hm hb hr hb' hsep hO
  rw [show c*(p.d/p.T)*target m u p.d = c*t*(d/T)*(m*(u/√t)/√d) by
    rw [hm'];change c*(t*d/T)*_ = _;ring,hm'] at htr
  rw [Unfold.restrict_cell_pi]
  refine le_trans (le_of_eq ?_) htr
  unfold trace mean
  refine congrArg _ (lintegral_congr fun P => sum_congr rfl fun π _ => ?_)
  rw [heat_sum]
  congr 1
  unfold miss
  split <;> split
  · rfl
  · rename_i he hn
    exact (hn he).elim
  · rename_i hn he
    exact (hn he).elim
  · rfl

end Bulk.NearIdeal
