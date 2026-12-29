module

public import Bulk.AgateExchange
public import Bulk.AgateClosed
public import Bulk.AgateAverage
public import Bulk.GapModel

/-! # Conditional pair bound for local repulsion in the rescaled gas -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Agate
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Block Route Glow Bright Pinned
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b u l : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D R B a F κ ξ A : ℝ}

open Gap

theorem concentrated (Θ : ℝ) {ω : ℝ} (hR : 0 < R) (hw : 0 < ω)
    (hd : 0 < δ) (hd' : δ ≤ 1/100) :
    ∃ ρ₀ L₀ t : ℝ, 1 ≤ ρ₀ ∧ 1 ≤ L₀ ∧ 0 < t ∧
      ∀ ρ ≥ ρ₀, ∀ v, Narrow v ρ R ω → ∀ T, 0 < T ∧ T ≤ Θ →
      ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
        ρ*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*ρ*L^3 →
        ∀ E : Event, 1 < prob E v L T (n+1) * (t*L^3) →
          1/2-12*δ ≤ meanOn v L T E (Half.fraction (n:=n)) := by
  let : ThermalWindow := ⟨Θ⟩
  let : Regime := narrow hw
  obtain ⟨ξ,L₁,t,hξ,hL₁,ht₀,H⟩ := Agate.exchange hd hd' hR
  refine ⟨max 1 (max (2/ξ) (2/δ)),max 1 L₁,t,le_max_left _ _,le_max_left _ _,ht₀,
    fun ρ hρ₀ v hv T ht L n hL hn hn' E hE => ?_⟩
  obtain ⟨h1,h2,h3⟩ := (show 1 ≤ ρ ∧ 2/ξ ≤ ρ ∧ 2/δ ≤ ρ by simpa only [max_le_iff] using hρ₀)
  obtain ⟨hl,hL'⟩ := max_le_iff.mp hL
  have hρ := one_pos.trans_le h1
  have hL0 := hL₁.trans_le hL'
  have h4 : 1/ρ < ξ := by
    rw [div_le_iff₀ hξ] at h2
    rw [div_lt_iff₀ hρ]
    linarith
  have ht' : IsLow ρ T := low_of_le ht.1 ht.2
  obtain ⟨m₀,hm₀⟩ := hv.kernels
  have hn1 : ρ*L^3/2 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast hn
  have hn2 : ((n+1:ℕ):ℝ) ≤ 2*ρ*L^3 := by exact_mod_cast hn'
  have hbig : 1 ≤ δ*((n+1:ℕ):ℝ) := by
    rw [div_le_iff₀ hd] at h3
    have hh := (le_mul_of_one_le_right hρ.le (one_le_pow₀ hl (n:=3)))
    linarith only [h3,mul_le_mul_of_nonneg_left hh hd.le,mul_le_mul_of_nonneg_left hn1 hd.le]
  have hp : 0 < prob E v L T (n+1) :=
    pos_of_mul_pos_left (one_pos.trans hE) (by positivity)
  refine Agate.pairs hp hd' hbig (Agate.normalized m₀ E hv.rep hL0 ht.1 ?_ hE)
  intro m hm
  obtain ⟨p₀,hp₀⟩ := H ρ T hρ h4 ht' L m (n+1) hL' (narrowGas hw (hm₀ m hm)) hv.range hn1 hn2
  exact ⟨p₀,fun p hp => hp₀ p hp E⟩

end Bulk.Agate
