module

public import Bulk.ScanReserve
public import Bulk.ScanBoxes

/-! # Choosing the time and the separation before the box size -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric

variable {P ν c C g ζ B : ℝ} [ThermalWindow]

lemma price_pos (hz : 0 < ζ) (hn : 0 < ν) (D : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ price ζ D ν t := by
  have := volume_pos' D
  unfold price
  positivity

lemma cheap (hc : 0 < c) (hC : 0 < C) (hn : 0 < ν) (hP : 0 < P) (g : ℝ) :
    ∃ B₀ κ : ℝ, 0 < B₀ ∧ 0 < κ ∧ ∀ B ρ s ζ δ, B₀ ≤ B → 0 < ρ → 1 ≤ s → s^2 ≤ P →
      0 < ζ → ρ*ζ^3 ≤ κ → 0 < δ → δ ≤ 2*s^2/B → ∀ v : Space → ℝ≥0∞, strength v ≤ 16/ρ →
        140608*C*ρ*ζ^3 ≤ ν/2 ∧
        Real.exp 1*(125*((limit c C*(ρ*s^3))*price ζ (7*P) ν (δ*strength v))) ≤
          budget energyUnit P g := by
  let D := 7*P
  let J := 256 + 64/ν*(16*(1+2*Spread.vol D))
  let M := Real.exp 1*125*(limit c C*P^3)*J
  have hD := volume_pos' D
  have hJ : 0 < J := by unfold J; positivity
  have hl : 0 < limit c C := by unfold limit; positivity
  have hM : 0 < M := by unfold M; positivity
  let κ := min (ν/2/(140608*C)) (budget energyUnit P g/M)
  have hk : 0 < κ := lt_min (by positivity) (div_pos (budget_pos energyUnit_pos P g) hM)
  refine ⟨2*P/κ,κ,by positivity,hk,fun B ρ s ζ δ hB hρ hs hs' hz hζ hd ht v hv => ?_⟩
  have hs0 : 0 < s := one_pos.trans_le hs
  have hsP : s ≤ P := by nlinarith
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hδ : δ ≤ κ := by
    rw [div_le_iff₀ hk] at hB
    rw [le_div_iff₀ hB0] at ht
    exact le_of_mul_le_mul_right (by nlinarith : δ*B ≤ κ*B) hB0
  have h1 : ρ*price ζ D ν (δ*strength v) ≤ κ*J := by
    have h2 : ρ*strength v ≤ 16 := by
      rw [mul_comm]
      exact (le_div_iff₀ hρ).mp hv
    have h3 : 0 ≤ strength v := ENNReal.toReal_nonneg
    calc
      _ = 256*(ρ*ζ^3)+64/ν*(δ*(ρ*strength v)*(1+2*Spread.vol D)) := by unfold price; ring
      _ ≤ 256*κ+64/ν*(κ*16*(1+2*Spread.vol D)) := by gcongr
      _ = _ := by unfold J; ring
  constructor
  · have ht := (le_div_iff₀ (by positivity : 0 < 140608*C)).mp (hζ.trans (min_le_left _ _))
    linarith only [ht]
  calc
    _ = Real.exp 1*125*(limit c C*s^3)*(ρ*price ζ D ν (δ*strength v)) := by dsimp [D]; ring
    _ ≤ Real.exp 1*125*(limit c C*P^3)*(κ*J) := by
      have := price_pos hz hn D (mul_nonneg hd.le (show 0 ≤ strength v from ENNReal.toReal_nonneg))
      gcongr
    _ = κ*M := by unfold M; ring
    _ ≤ _ := (le_div_iff₀ hM).mp (min_le_right _ _)

lemma lengths {K : ℝ} (hL : 0 < L) (hK : 256 * energyUnit ≤ K) (hs : IsScale ρ L K B k δ) :
    1 ≤ L/k ∧ (L/k)^2 ≤ 1024*K ∧ 2 ≤ L := by
  have hs0 : 0 < L / k := div_pos hL (by exact_mod_cast NeZero.pos k)
  have hbig := side_large (hK.trans hs.side_lower)
  have hk : (1:ℝ) ≤ k := by exact_mod_cast NeZero.one_le
  exact ⟨by nlinarith,by linarith [side_small (sq_nonneg _) hs.side_upper],
    by nlinarith [div_le_self hL.le hk]⟩

end Bulk.Scan
