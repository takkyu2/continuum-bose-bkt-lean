module

public import Bulk.GlowFlags
public import Bulk.ScanEnvironment
public import Bulk.CountBoundMany

/-! # A single finite-scale environment for all later mark densities and caps -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Glow
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D : ℝ}


def model (v : Space → ℝ≥0∞) (k : ℕ) (s h r B α : ℝ) (m K M : ℕ) : Par :=
  ⟨v,k,s,h,r,1/4,lowerConst B,α,m,K,M⟩

variable [ThermalWindow] [Regime] {A a B κ ξ : ℝ}

def Stable (H B c C D κ A a ξ : ℝ) : Prop :=
  ∀ ρ T : ℝ, 0 < ρ → 1/ρ < ξ → IsLow ρ T →
    ∀ θ : ℝ, A*Real.exp (-(a*ρ)) ≤ θ →
    ∀ (s : ℝ) (m n k q₀ : ℕ) [NeZero k], boxLength H ≤ k*s → ∀ gas : Matter ρ m,
      ρ*(k*s)^3/2 ≤ n → (n:ℝ) ≤ 2*ρ*(k*s)^3 →
      IsScale ρ (k*s) H B k (1/T/2^q₀) →
      ∃ p₀ : ℕ, ∀ p ≥ p₀, q₀ ≤ p → ∀ j : ℕ, j+1 = 2^(p-q₀) →
        ∀ (hj : 2*(j+1) ≤ 2^p-1) (r : ℝ), 0 < r → r ≤ 1 → ρ*r^3 ≤ κ →
        Second gas.core (k*s) T ρ D m n k (2^p-1) ∧
          ∀ (α : ℝ) (K M : ℕ),
          let X := model gas.core k s (1/T/2^p) r B α m K M
          letI : NeZero X.N := inferInstanceAs (NeZero k)
          Fair X ρ T c C θ n hj

set_option maxHeartbeats 660000 in
theorem uniform (hδ : 0 < δ) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∃ B c C D κ A a ξ : ℝ,
      256 * energyUnit ≤ H ∧ 8*H ≤ B ∧ 0 < c ∧ 4*c ≤ δ ∧ 0 < C ∧
      0 < D ∧ 0 < κ ∧ 0 < A ∧ 0 < a ∧ 0 < ξ ∧ Stable H B c C D κ A a ξ := by
  obtain ⟨H₁,hE⟩ := Scan.environment_precise 1
    (by norm_num : (0:ℝ)<1/4/2) (by norm_num) hδ
  obtain ⟨d,H₂,ξ₂,hd,hH₂,hξ₂,hF⟩ := CountBound.exists_many_bound
  refine ⟨max H₁ H₂,hH₂.trans (le_max_right _ _),fun H hH => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hH
  obtain ⟨c,C,B,ξ₁,A,a,κ,hc,hl,hC,hK,hB,_,hξ₁,hA,ha,hκ,he⟩ := hE H h₁
  let D := (4*d)^2+256
  refine ⟨B,c,C,D,κ,A,a,min ξ₁ (min ξ₂ 1),hK,hB,hc,hl,hC,by unfold D;positivity,hκ,hA,ha,
    by positivity,?_⟩
  intro ρ T hρ hr hT θ hθ s m n k q₀ hk hL gas hn hn' hs
  simp only [lt_min_iff] at hr
  obtain ⟨hr₁,hr₂,hr₃⟩ := hr
  have hL1 := (boxLength_ge H).trans hL
  have hL0 := one_pos.trans_le hL1
  have hμ : 1 ≤ ρ * ((k:ℝ)*s/k)^3 := by
    rw [div_lt_iff₀ hρ] at hr₃
    linarith [Environment.mean_lower hL0 hρ hK hs]
  have hn4 : (n:ℝ) ≤ 4*ρ*(k*s)^3 := by
    exact hn'.trans (by gcongr; norm_num)
  obtain ⟨p₁,hp₁⟩ := he ρ T hρ hr₁ hT θ hθ (k*s) m n k q₀ hL gas hn hn' hs
  obtain ⟨p₂,hp₂⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr
    fun x : Cell k => Filter.eventually_atTop.mpr (hF ρ T hρ hr₂ hT (k*s) m n k {x}
      hL1 gas hn4 (NeZero.pos k) (h₂.trans hs.side_lower) (Finset.singleton_nonempty x)))
  refine ⟨max p₁ p₂, fun p hp hqp j heq hj r hr hr1 hk' => ⟨?_,?_⟩⟩
  · intro x
    have hm := (hp₂ p ((le_max_right _ _).trans hp) x).2
    refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Finset.card_singleton,Nat.cast_one,mul_one]
    unfold D
    have hw := one_le_pow₀ hμ (n:=2)
    linarith only [hw]
  · have he' := hp₁ p ((le_max_left _ _).trans hp) hqp j heq hj r hr hr1 hk'
    intro α K M
    exact he'

end Bulk.Glow
