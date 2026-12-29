module

public import Bulk.GlowYield
public import Bulk.FlagProbabilitySum

/-! # The same reserve controls both the occupied rows and the joint flag bound -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Glow
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D : ℝ}


open FlagProbability

variable {a : ℝ} [NeZero X.N] {hj : 2*(j+1) ≤ J}

theorem Fair.rare (h : Fair X ρ T c C θ n hj) (hv : Measurable X.v)
    (hL : 0 < X.L) (hν : X.ν/2 < 1) (hθ : 0 ≤ θ) (ht : θ ≤ p/4)
    (ha : 0 < a) (hμ : a ≤ ρ*X.s^3) (hα : X.α = a/(ρ*X.s^3))
    (hm : MarkBound c C (p/4) (121^3) (8*X.M₁+1) a X.K) :
    Rare X n j J T X.r₀ p hj := by
  have he (U : Finset (Cell X.N)) :
      gridMean X.v X.L T X.m (fun w : Legs n J => if ∀ x ∈ U,
        ¬ IsReserved X.v ρ X.L X.h X.r₀ (X.ν/2) c C X.m
          (firsts hj w) (seconds hj w) (ends hj w) x then 1 else 0)
        ≤ ENNReal.ofReal (θ^U.card) := by
    refine le_trans ?_ (h U)
    exact Environment.gridMean_if_le fun w hw x hx hr => hw x hx hr.1
  have h1 : a ≤ ρ*(X.L/X.N)^3 := by rwa [length_side]
  have hp := hθ.trans ht
  intro V
  have h2 := gridMean_flagBound_le hv hj hm hL le_rfl hν ha h1 hp hp hθ he V
  rw [length_side,← hα] at h2
  refine h2.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ _))
  linarith

end Bulk.Glow
