module

public import Bulk.DenseFree
public import Bulk.DenseCost

/-! # Two-sided free energy of the dilute gas with fixed physical potential -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

open Filter Topology

theorem energy_limit [ThermalWindow] (hw : 0 < ω) :
    ∃ a D : ℝ, 0 < a ∧ 0 < D ∧ ∀ ρ T : ℝ, D ≤ ρ → IsLow ρ T →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ) (v : Space → ℝ≥0∞), IsRepulsive v →
      (∃ m₀ : ℕ, ∀ m ≥ m₀, KernelTest v ρ ω m) → L₀ ≤ L →
      ρ*L^3/2 ≤ n → (n:ℝ) ≤ 2*ρ*L^3 →
      let Z := (partitionFunction v L T n 0).re
      Z ≤ Real.exp (-a * (energyUnit/T) * (ρ*L^3)) ∧
      1 ≤ Real.exp (5 * (energyUnit/T) * (ρ*L^3)) * Z := by
  obtain ⟨a,D,ha,hD,h⟩ := free hw
  refine ⟨a,D,ha,hD,fun ρ T hρ hT => ?_⟩
  obtain ⟨L₀,hL₀,h⟩ := h ρ T hρ hT
  refine ⟨L₀,hL₀,fun L n v hv he hL hn hn' => ?_⟩
  obtain ⟨m₀,hm⟩ := he
  have hh := LimitLower.tendsto_fieldTrace hv.measurable (hL₀.trans_le hL) hT.1 n
  constructor
  · refine le_of_tendsto hh ?_
    filter_upwards [eventually_ge_atTop m₀] with m h₀
    exact (h L m n v (hm m h₀) hL hn hn').1
  · refine ge_of_tendsto (hh.const_mul _) ?_
    filter_upwards [eventually_ge_atTop m₀] with m h₀
    exact (h L m n v (hm m h₀) hL hn hn').2

theorem fixed_energy {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A : ℝ} (hA : 0 < A) :
    ∃ d₀ a C : ℝ, 0 < d₀ ∧ 0 < a ∧ 0 < C ∧
    ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ n → (n:ℝ) ≤ 2*d*L^3 →
      let Z := (partitionFunction v L T n 0).re
      0 < Z ∧ a*d^2*L^3 ≤ -T * Real.log Z ∧ -T * Real.log Z ≤ C*d^2*L^3 := by
  let I := strength v
  have hI : 0 < I := hi
  letI : ThermalWindow := ⟨A/I⟩
  obtain ⟨ω,R,hv'⟩ := portion hv hi
  have hu := energyUnit_pos
  obtain ⟨a,D,ha,hD,h⟩ := energy_limit hv'.fraction
  obtain ⟨d₀,hd₀,hs⟩ := hv'.densities D hD
  refine ⟨d₀,a*energyUnit*I,5*energyUnit*I,hd₀,by positivity,by positivity,
    fun d T hd hd' hT hT' => ?_⟩
  let b := √(I*d)
  have hb : 0 < b := by unfold b; positivity
  have he : b^2 = I*d := Real.sq_sqrt (by positivity)
  let ρ := d / b^3
  obtain ⟨hρ,_,hm⟩ := hs d hd hd'
  have ht : T/b^2 ≤ A/I := by
    rw [he,div_le_div_iff₀ (by positivity) hI]
    linarith only [mul_le_mul_of_nonneg_left hT' hI.le]
  obtain ⟨L₁,hL₁,h⟩ := h ρ (T/b^2) hρ (low_of_le (by positivity) ht)
  refine ⟨L₁/b,by positivity,fun L n hL hn hn' => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hL' : L₁ ≤ b*L := (div_le_iff₀' hb).mp hL
  have hn₁ : ρ*(b*L)^3 = d*L^3 := by unfold ρ;field_simp
  have hx := Normal.scaled_legal hv hb
  have hdil := Dilate.partition hb hv hx (Normal.scaled_law hb v) hL0 hT
  have hc := h (b*L) n _ hx hm hL' (by rw [hn₁];assumption) (by rw [mul_assoc,hn₁];linarith)
  have hp := Tag.partition_pos hv hL0 hT n
  refine ⟨hp,?_⟩
  have hbound := take_log (a:=a*energyUnit*I*d^2*L^3) (b:=5*energyUnit*I*d^2*L^3) hT hp one_pos
  simp only [hdil,hn₁] at hc
  rw [he] at hc
  simp only [mul_one,Real.log_one,mul_zero,add_zero] at hbound
  apply hbound
  · convert hc.1 using 2
    field_simp <;> ring
  · convert hc.2 using 3
    field_simp <;> ring

end Bulk.Dense
