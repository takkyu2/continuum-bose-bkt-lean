module

public import Bulk.ScanTail
public import Bulk.ScanLight

/-! # Uniform control over all families of spectator paths -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric

open Filter

variable [ThermalWindow] [Regime]

theorem boxes {θ : ℝ} (hθ : 0 < θ) :
    ∃ K g ρ₁ : ℝ, 1 ≤ K ∧ 0 < g ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → 1/ρ < ρ₁ → IsLow ρ T → ∀ (L : ℝ) (m n k q' q : ℕ) [NeZero k] (P : ℝ),
        1 ≤ L → ∀ gas : Matter ρ m, (n : ℝ) ≤ 4 * ρ * L ^ 3 → K ≤ (L / k) ^ 2 * energyScale ρ →
        3 ≤ q' → q' ≤ q → 1 ≤ 1 / T / 2 ^ q' * energyScale ρ → 1 / T / 2 ^ q' * energyScale ρ ≤ 2 →
        1 ≤ L/k → (L / k) ^ 2 ≤ P →
          ∃ p₀ : ℕ, ∀ p ≥ p₀, q ≤ p → ∀ (f : Fee L (2 ^ (p-q))) (A ε : ℝ), 0 ≤ A → 0 ≤ ε →
            Real.exp 1 * (125 * (A * ε)) ≤ budget energyUnit P g → f.Small (1/T/2^q) ε →
            ∀ (U : Finset (Box k)), U.Nonempty → ∀ t, t+2^(p-q) ≤ 2^p-1 →
              gridMean gas.core L T m (fun W : Legs n (2^p-1) =>
                if event f U A (θ*(ρ*(L/k)^3)) (segment t (2^(p-q)) W) then 1 else 0) ≤
                ENNReal.ofReal ((4 * Real.exp (-(θ/110 * ρ))) ^ U.card) := by
  obtain ⟨K,g,ρ₁,hK,hg,hρ₁,h⟩ := moment (by positivity : 0 < θ/6000)
  refine ⟨K,g,ρ₁,hK,hg,hρ₁,fun ρ T hρ hρ' ht => ?_⟩
  have h := h ρ T hρ hρ' ht
  intro L m n k q' q _ P hL gas hn hK' hq hq' hτ hτ' hs hP
  have hmain := h L m n k q' q
  have hL₀ := one_pos.trans_le hL
  obtain ⟨p₀,hp⟩ := eventually_atTop.mp (eventually_all.mpr
    (fun U : {U : Finset (Box k) // U.Nonempty} =>
      eventually_atTop.mpr (hmain (boxNear 1 U.1) P hL gas hn hK' hq hq' hτ hτ' hP (by
        obtain ⟨x,hx⟩ := U.2
        exact ⟨x,mem_boxNear.mpr ⟨x,hx,by simp⟩⟩))))
  refine ⟨p₀,fun p hpp hqp f A ε ha he hc hf U hU => ?_⟩
  have hrr : 2 ^ (p - q) ≤ 2 ^ (p - q') := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h8r : 8 * 2 ^ (p - q') ≤ 2 ^ p := by
    calc 8 * 2 ^ (p - q') = 2 ^ (3 + (p - q')) := by rw [pow_add]; norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact tail hU hθ hρ hs (gas.rep hρ).measurable hL₀ ht.1 (2 * 2 ^ (p-q')) (by omega)
    (hp p hpp ⟨U,hU⟩ hqp (alert f U A) (adapted_alert f U A) (nonneg f U A)
      (fun i W => alert_light f U A W i hL₀ hs energyUnit_pos ha he hc hf))

end Bulk.Scan
