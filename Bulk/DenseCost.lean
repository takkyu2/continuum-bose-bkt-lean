module

public import Bulk.DenseLimit
public import Bulk.DenseLog
public import Bulk.DilatePartition

/-! # Particle cost over a mesoscopic interval at fixed physical repulsion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

theorem cost_window {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A : ℝ} (hA : 0 < A) :
    ∃ d₀ a C H α : ℝ, 0 < d₀ ∧ 0 < a ∧ 0 < C ∧ 0 < H ∧ 0 < α ∧ α ≤ 1/8 ∧
    ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n i : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ n → (n:ℝ) ≤ 2*d*L^3 → H ≤ i*√d → (i:ℝ) ≤ α*d*L^3 →
      let Z := fun j => (partitionFunction v L T j 0).re
      let Δ := -T * Real.log (Z n) + T * Real.log (Z (n-i))
      0 < Z n ∧ 0 < Z (n-i) ∧ a*d*i ≤ Δ ∧ Δ ≤ C*d*i := by
  let I := strength v
  have hI : 0 < I := hi
  letI : ThermalWindow := ⟨A/I⟩
  obtain ⟨ω,R,hv'⟩ := portion hv hi
  have hu := energyUnit_pos
  obtain ⟨a,H,α,D,ha,hH,hα,hα',hD,h⟩ := limit hv'.fraction
  obtain ⟨d₀,hd₀,hs⟩ := hv'.densities D hD
  refine ⟨d₀,a*energyUnit*I,2*energyUnit*I,H/(I*√I),α,hd₀,by positivity,by positivity,
    by positivity,hα,hα',fun d T hd hd' hT hT' => ?_⟩
  let b := √(I*d)
  have hb : 0 < b := by unfold b; positivity
  have he : b^2 = I*d := Real.sq_sqrt (by positivity)
  let ρ := d / b^3
  obtain ⟨hρ,_,hm⟩ := hs d hd hd'
  have ht : T/b^2 ≤ A/I := by
    rw [he,div_le_div_iff₀ (by positivity) hI]
    linarith only [mul_le_mul_of_nonneg_left hT' hI.le]
  obtain ⟨L₁,hL₁,h⟩ := h ρ (T/b^2) hρ (low_of_le (by positivity) ht)
  refine ⟨L₁/b,by positivity,fun L n i hL hn hn' hi' hi'' => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hL' : L₁ ≤ b*L := (div_le_iff₀' hb).mp hL
  have hn₁ : ρ*(b*L)^3 = d*L^3 := by unfold ρ;field_simp
  have hx := Normal.scaled_legal hv hb
  have hdil := Dilate.partition hb hv hx (Normal.scaled_law hb v) hL0 hT
  have hc := h (b*L) n i _ hx hm hL' (by rw [hn₁];assumption)
    (by rw [mul_assoc,hn₁]; linarith) (count_change hH hI hd rfl hi')
    (by rw [mul_assoc,hn₁]; linarith)
  have hp := Tag.partition_pos hv hL0 hT
  refine ⟨hp n,hp (n-i),take_log hT (hp n) (hp (n-i)) ?_ ?_⟩
  · have hl := hc.1
    simp only [hdil] at hl
    rw [he] at hl
    convert hl using 3
    field_simp <;> ring
  · have hl := hc.2
    simp only [hdil] at hl
    rw [he] at hl
    convert hl using 3
    field_simp <;> ring

end Bulk.Dense
