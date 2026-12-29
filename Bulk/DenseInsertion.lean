module

public import Bulk.DenseBatch

/-! # An insertion estimate using the integral of the potential alone -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

variable [ThermalWindow]

lemma quarter {D : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (h : 1 / ρ < 1 / D^4) :
    ∃ z : ℝ, D ≤ z ∧ ρ = z^4 := by
  let z := ρ ^ ((4:ℝ)⁻¹)
  have hz : z^4 = ρ := by unfold z; rw [← Real.rpow_mul_natCast hρ.le];norm_num
  refine ⟨z,le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by unfold z; positivity) ?_,hz.symm⟩
  rw [hz]
  exact ((one_div_lt_one_div hρ (by positivity)).mp h).le

theorem insertion :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ ρ T, 0 < ρ → 1 / ρ < δ → IsLow ρ T → ∀ (L : ℝ) (m n : ℕ) (v : Space → ℝ≥0∞), 1 ≤ L → IsRepulsive v → strength v ≤ 16/ρ →
      (n : ℝ) ≤ 8 * ρ * L ^ 3 → ∀ i ≤ n,
        fieldTrace v L T m (n - i) 0 ≤
          Real.exp (energyScale ρ / T * i + ε * energyScale ρ / T * ρ) *
            fieldTrace v L T m n 0 := by
  intro ε hε
  let u := energyUnit
  have hu : 0 < u := energyUnit_pos
  have hu' : 256 ≤ u := energyUnit_ge
  let D := max (max 4 (1/ε)) (max (10321920*u^7) (traceUnit^2*4096*u))
  have hD : 0 < D := lt_max_of_lt_left (lt_max_of_lt_left (by norm_num))
  refine ⟨1/D^4, by positivity, fun ρ T hρ hb ht => ?_⟩
  have hT := ht.1
  have htu : T ≤ u := by unfold u;linarith [ht.2.1,energyUnit_pos]
  have hthermal : thermal T ≤ u :=
    le_trans (Real.rpow_le_rpow hT.le (by linarith : T ≤ 2*T) (by norm_num : (0:ℝ) ≤ 3/2)) ht.2.2
  obtain ⟨z,hz,rfl⟩ := quarter hD hρ hb
  obtain ⟨⟨h4,he⟩,⟨h1,h2⟩⟩ := (show (4 ≤ z ∧ 1/ε ≤ z) ∧
    (10321920*u^7 ≤ z ∧ traceUnit^2 * 4096 * u ≤ z) by simpa [D,max_le_iff] using hz)
  have hz0 := hD.trans_le hz
  have he' : z ≤ ε*z^4 := by
    rw [div_le_iff₀ hε] at he
    calc
      _ ≤ z*(z*ε) := le_mul_of_one_le_right hz0.le he
      _ = ε*z^2 := by ring
      _ ≤ _ := by gcongr <;> linarith
  intro L m n v hL hv hs hn i hi
  have hx : 0 < L := one_pos.trans_le hL
  have hcap : thermal (max T 1) ≤ u := by
    rcases le_total T 1 with h|h
    · rw [max_eq_right h,thermal,Real.one_rpow]; linarith
    rwa [max_eq_left h]
  refine (batch hv hT hx hL hu htu hcap h4 h1 h2 hs hε he' m hn i hi).trans ?_
  have hz' := (Soft.canonical_pos hv.measurable hx hT m n).le
  rw [energyScale]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (add_le_add ?_ ?_)) hz'
  · gcongr
  · have : 1 ≤ energyUnit := by linarith [energyUnit_ge]
    rw [div_mul_eq_mul_div,mul_assoc]
    gcongr
    exact le_mul_of_one_le_left (by positivity) this

end Bulk.Dense
