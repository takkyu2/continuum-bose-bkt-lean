module

public import Bulk.DenseIdeal
public import Bulk.DenseInsertion
public import Bulk.LocalZero

/-! # An extensive free-energy comparison valid even for very small temperatures -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

variable [ThermalWindow]

theorem free (hw : 0 < ω) :
    ∃ a D : ℝ, 0 < a ∧ 0 < D ∧ ∀ ρ T : ℝ, D ≤ ρ → IsLow ρ T →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (m n : ℕ) (v : Space → ℝ≥0∞), KernelTest v ρ ω m → L₀ ≤ L →
      ρ*L^3/2 ≤ n → (n:ℝ) ≤ 2*ρ*L^3 →
      let Z := fieldTrace v L T m n 0
      Z ≤ Real.exp (-a * (energyUnit/T) * (ρ*L^3)) ∧
      1 ≤ Real.exp (5 * (energyUnit/T) * (ρ*L^3)) * Z := by
  obtain ⟨c,hc,hc',h⟩ := exists_scale hw
  obtain ⟨δ,hδ,hs⟩ := h (1/16) (by norm_num)
  obtain ⟨ε,hε,ins⟩ := insertion 1 one_pos
  let b := c/384
  have hb : 0 < b := by unfold b;positivity
  let u := energyUnit
  have hu := energyUnit_pos
  let D := max (max (2/δ) (2/ε)) ((1+1/b)*12*u/b)
  have hD : 0 < D := by unfold D;positivity
  refine ⟨c/128,D,by positivity,hD,fun ρ T hρ hT => ?_⟩
  have hp := hD.trans_le hρ
  obtain ⟨⟨hs',hi'⟩,he'⟩ := max_le_iff.mp hρ |>.imp_left max_le_iff.mp
  have hs₀ : 1/ρ < δ := (div_lt_iff₀' hp).mpr (by linarith [(div_le_iff₀ hδ).mp hs'])
  have hi₀ : 1/ρ < ε := (div_lt_iff₀' hp).mpr (by linarith [(div_le_iff₀ hε).mp hi'])
  have ins := ins ρ T hp hi₀ hT
  refine ⟨1,one_pos,fun L m n v hv hl hn hn' => ?_⟩
  have hL0 := one_pos.trans_le hl
  have hv' := hv.rep.measurable
  have ht := hT.1
  have htu : T ≤ energyUnit := by linarith [hT.2.1]
  have hx : 0 < ρ*L^3 := by positivity
  constructor
  · obtain ⟨s,_,hcap,hbox⟩ := hs ρ hp hs₀ L 1 hL0 (by
      simp only [Nat.cast_one,div_one,energyScale];exact le_mul_of_one_le_left hu.le (one_le_pow₀ hl))
    rw [Nat.cast_one,div_one] at hcap
    have h₁ := box_one hv' hL0 ht (hbox m v hv n)
    have h₂ := entropy hb hT hl ((div_le_iff₀' hb).mp he') hn'
    have h₃ := h₁.trans (mul_le_mul_right h₂ _)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add] at h₃
    refine ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h₃).trans (Real.exp_le_exp.mpr ?_)
    unfold energyScale b
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hcap (by positivity : 0 ≤ energyUnit),
      mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ energyUnit),
      mul_le_mul_of_nonneg_right htu (by positivity : 0 ≤ ρ*L^3)]
  · rw [mul_assoc (5:ℝ)]
    exact Local.vacuum_bound hv' hL0 ht hu hp hl (by linarith)
      (by simpa [energyScale] using ins L m n v hl hv.rep hv.total (by linarith))

end Bulk.Dense
